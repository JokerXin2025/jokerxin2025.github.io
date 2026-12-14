import Lean.Elab.ElabRules
import Lean.Parser.Term
import ProofScript.Core.BuildMode
import ProofScript.Core.Language
import ProofScript.Core.ModuleExtensionEntries
import ProofScript.Utils.Linter
import ProofScript.Info.Freeze

open Lean Elab Command
open Lean.Parser.Command (docComment macroArg)


namespace ProofScript

structure Component where
  kind : String
  label : Option Name := none
  lang : Language := .en
  source : Option String := none
  value : Json
deriving Inhabited

instance : ToJson Component where
  toJson component :=
    Json.mkObj <|
      [("kind", toJson component.kind)] ++
      (component.label.map (fun label => ("label", toJson (label.toString (escape := false))))).toList ++
      [("lang", toJson component.lang), ("source", toJson component.source), ("value", component.value)]

/-- Each component is committed immediately to the defining module's .olean. -/
initialize pageComponentExt : SimplePersistentEnvExtension Component Unit ←
  registerSimplePersistentEnvExtension {
    name := `ProofScript.pageComponents
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => ()
}

def modulePageComponents (env : Environment) (owner : Name) : Array Component :=
  moduleExtensionEntries pageComponentExt env owner

/-- Stage components are defined like page components but are embedded by proofs, not the page flow. -/
initialize stageComponentExt : SimplePersistentEnvExtension Component Unit ←
  registerSimplePersistentEnvExtension {
    name := `ProofScript.stageComponents
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => ()
}

def moduleStageComponents (env : Environment) (owner : Name) : Array Component :=
  moduleExtensionEntries stageComponentExt env owner

syntax componentMetaEntry := ident " := " term
syntax componentMeta := "(" sepBy1(componentMetaEntry, ", ") ")"
syntax componentTitle := "(" &"title" " := " str ")"

/-- Annotate metadata keys whose names are fields of `structName`, without validating or consuming them. -/
private def addMetadataKeyInfo {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m]
    [MonadInfoTree m] (structName : Name) (fields : List Name) (stx : Syntax) : m Unit := do
  for entry in stx[1].getSepArgs do
    match entry with
    | `(componentMetaEntry| $key:ident := $_value:term) =>
        Elab.addCompletionInfo (.fieldId key.raw (some key.getId) {} structName)
        let field := key.getId.eraseMacroScopes
        if fields.contains field then Elab.addConstInfo key.raw (structName ++ field)
    | _ => pure ()

private def isAsciiAlpha (c : Char) : Bool := c.toNat < 128 && c.isAlpha
private def isAsciiAlphanum (c : Char) : Bool := c.toNat < 128 && c.isAlphanum

def validComponentLabel (label : String) : Bool :=
  if label.isEmpty then false
  else
    let chars := label.toList
    isAsciiAlpha chars.head! && chars.tail.all fun c => isAsciiAlphanum c || c == '-' || c == '_'

/-- The entries of `componentMeta`, which accepts only `label` and `lang`. A title is given with
    `componentTitle` instead. -/
structure ComponentMetadata where
  label : Option Name := none
  lang : Language := .en

/-- Parse `componentMeta` entries, rejecting unknown and duplicate keys. -/
private def parseMetadataEntries (stx : Syntax) : CoreM ComponentMetadata := do
  let mut label : Option Name := none
  let mut lang : Option Language := none
  for entry in stx[1].getSepArgs do
    match entry with
    | `(componentMetaEntry| $key:ident := $value:term) =>
        match key.getId.eraseMacroScopes.toString with
        | "label" =>
            if label.isSome then throwErrorAt key "duplicate component metadata field 'label'"
            let `(term| $id:ident) := value
              | throwErrorAt value "component label must be an identifier"
            let name := id.getId.eraseMacroScopes
            unless validComponentLabel (name.toString (escape := false)) do
              throwErrorAt value "component label must match [A-Za-z][A-Za-z0-9_-]*"
            label := some name
        | "lang" =>
            if lang.isSome then throwErrorAt key "duplicate component metadata field 'lang'"
            lang := some (← InfoCodec.decode (α := Language) value)
        | other => throwErrorAt key s!"unknown component metadata field '{other}'"
    | _ => throwErrorAt entry "invalid component metadata"
  return { label, lang := lang.getD .en }

/-- The text of an optional `(title := "…")`. The parser guarantees a string literal. -/
def componentTitleText (title? : Option (TSyntax ``componentTitle)) : Option String :=
  title?.bind fun title => (title.raw.getArg 3).isStrLit?

/-- The component being committed. `page_component` supplies it to the body, and theorem
    declarations supply it when committing their page data. -/
class PageComponentScope where
  kind : String
  label : Option Name
  lang : Language
  stage : Bool := false

private def withPageComponentScope (kind : String) (stage : Bool) (meta? : Option (TSyntax ``componentMeta))
    (action : PageComponentScope → CommandElabM Unit) : CommandElabM Unit := do
  let metadata ← match meta? with
    | some stx =>
        addMetadataKeyInfo ``Component [`label, `lang] stx.raw
        for entry in stx.raw[1].getSepArgs do
          match entry with
          | `(componentMetaEntry| $key:ident := $value:term) =>
              if key.getId.eraseMacroScopes == `lang then
                liftCoreM <| InfoCodec.annotate (α := Language) value
          | _ => pure ()
        liftCoreM <| parseMetadataEntries stx.raw
    | none => pure {}
  action { kind, label := metadata.label, lang := metadata.lang, stage }

private def runPageBuild [PageComponentScope]
    (action : Unit → Lean.Elab.Command.CommandElabM Unit)
    : Lean.Elab.Command.CommandElabM Unit :=
  -- CommandElabM is a reader: delay constructing the action until the gate
  -- actually runs it, including any initial pure expressions in the block.
  whenPageBuild (fun context => action () context)

/-/ Gate an indented `CommandElabM` sequence behind the page-build mode.

    This is intentionally a `doElem`, so callers can keep editor-only work before
    the gated sequence:

    ```lean
    page_component "figure" &"figure" titleOpt?:(componentTitle)? path:str => do
      when_page_build
        commitPageComponent (toJson value) (keepSource := false)
    ``` -/
macro "when_page_build" sequence:doSeq : doElem =>
  `(doElem| runPageBuild (fun () => do $sequence:doSeq))

/-- Commits the component described by the enclosing `PageComponentScope`, carrying its kind, label
    and language. `#stage` components go to `stageComponentExt`, outside the page flow. Requests are
    committed together with the component so failed elaboration cannot leave orphan requests. Label
    uniqueness is checked for the whole library by `ProofScript.labelWarnings`. -/
def commitPageComponent [scope : PageComponentScope] (value : Json)
    (requests : InfoRequests := {}) (keepSource : Bool := true) :
    CommandElabM Unit := whenPageBuild do
  let ref ← getRef
  let source := if keepSource then (ref.getSubstring? (withLeading := false) (withTrailing := false)).map toString else none
  let component : Component := {
    kind := scope.kind,
    label := scope.label,
    lang := scope.lang,
    source,
    value
  }
  let updated := infoRequestExt.addEntry (← getEnv) requests
  if scope.stage then
    setEnv <| stageComponentExt.addEntry updated component
  else
    setEnv <| pageComponentExt.addEntry updated component

/-/ Define a page command `#page [componentMeta] <args> ...` and a stage command
    `#stage [componentMeta] <args> ...` with the same syntax. `#page` commits to the page flow,
    while `#stage` commits to the stages that proofs embed by label.

    The string literal after `page_component` is the component kind. The optional
    `(label := …, lang := …)` directly after the keyword is parsed for every component,
    and the RHS receives it through `PageComponentScope`.

    Arguments use the same syntax as native `elab`; literal keywords are written
    as `&"name"`. The RHS has type `Lean.Elab.Command.CommandElabM Unit`.

    Page-only work inside the RHS uses `when_page_build`; editor annotations can
    remain outside it. -/
macro doc?:(docComment)? "page_component" kind:str
    args:(macroArg)* " => " rhs:term : command => do
  let page ← `(macroArg| "#page")
  let stage ← `(macroArg| "#stage")
  -- Keep the category unscoped, as Lean's elab_rules dispatches on its name.
  let category := mkIdent `command
  let pageCommand ← `(command| $[$doc?:docComment]? elab $page:macroArg meta?:(componentMeta)?
      $args:macroArg* : $category:ident => do
    Lean.Elab.Command.allowHashCommandLint do
      withPageComponentScope $(quote kind.getString) false meta? fun scope =>
        letI : PageComponentScope := scope
        let action : Lean.Elab.Command.CommandElabM Unit := $rhs
        action)
  let stageCommand ← `(command| elab $stage:macroArg meta?:(componentMeta)?
      $args:macroArg* : $category:ident => do
    Lean.Elab.Command.allowHashCommandLint do
      withPageComponentScope $(quote kind.getString) true meta? fun scope =>
        letI : PageComponentScope := scope
        let action : Lean.Elab.Command.CommandElabM Unit := $rhs
        action)
  return ⟨mkNullNode #[pageCommand.raw, stageCommand.raw]⟩

end ProofScript
