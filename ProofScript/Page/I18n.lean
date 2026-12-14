/-
    ProofScript.Page.I18n
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import ProofScript.Core.Language
import ProofScript.Core.Codec
import ProofScript.Page.Core
import ProofScript.Core.ProofText

open Lean Elab Command
open Lean.Parser

namespace ProofScript

structure I18nTranslation where
  lang : Language
  payload : Json
deriving Inhabited

structure I18nEntry where
  kind : String
  label : Name
  translations : Array I18nTranslation
deriving Inhabited

initialize i18nEntryExt : SimplePersistentEnvExtension I18nEntry Unit ←
  registerSimplePersistentEnvExtension {
    name := `ProofScript.i18nEntries
    addEntryFn := fun _ _ => ()
    addImportedFn := fun _ => () }

def allPageComponents (env : Environment) : Array Component := Id.run do
  let mut result := #[]
  for modName in env.header.moduleNames do
    result := result ++ moduleExtensionEntries pageComponentExt env modName
  result := result ++ moduleExtensionEntries pageComponentExt env env.mainModule
  return result

def allStageComponents (env : Environment) : Array Component := Id.run do
  let mut result := #[]
  for modName in env.header.moduleNames do
    result := result ++ moduleExtensionEntries stageComponentExt env modName
  result := result ++ moduleExtensionEntries stageComponentExt env env.mainModule
  return result

def moduleI18nEntries (env : Environment) (owner : Name) : Array I18nEntry :=
  moduleExtensionEntries i18nEntryExt env owner

def allI18nEntries (env : Environment) : Array I18nEntry := Id.run do
  let mut result := #[]
  for modName in env.header.moduleNames do
    result := result ++ moduleExtensionEntries i18nEntryExt env modName
  result := result ++ moduleExtensionEntries i18nEntryExt env env.mainModule
  return result

declare_syntax_cat i18nProofTextEntry
syntax term " => " ProofText.proofTextBody : i18nProofTextEntry
syntax i18nProofTextEntries := "[" sepByIndentSemicolon(i18nProofTextEntry) "]"

syntax i18nFieldAssign := ident " := " term
syntax i18nFields := "(" sepBy1(i18nFieldAssign, ", ") ")"
declare_syntax_cat i18nFieldEntry
syntax term " => " i18nFields : i18nFieldEntry
syntax i18nFieldEntries := "[" sepByIndentSemicolon(i18nFieldEntry) "]"

/-- Extract `(langStx, bodyStx, entryStx)` triples from `[ lang => body ; ... ]`. -/
def unpackI18nEntries (entries : Syntax) : CommandElabM (Array (TSyntax `term × Syntax × Syntax)) := do
  let items := entries[1].getSepArgs
  items.mapM fun item => do
    let args := item.getArgs
    let some langStx := args[0]? | throwErrorAt item "expected `<lang> => ...` entry"
    let some bodyStx := args[2]? | throwErrorAt item "expected `<lang> => ...` entry"
    return (⟨langStx⟩, bodyStx, item)

/-- Annotate language terms in `add_i18n` for editor hover support. -/
def annotateI18nLangs (entries : Syntax) : CommandElabM Unit := do
  for item in entries[1].getSepArgs do
    if let some langStx := item.getArgs[0]? then
      liftCoreM <| InfoCodec.annotate (α := Language) ⟨langStx⟩

/-- Validate the target label and record translated payloads in `i18nEntryExt`. -/
def commitI18nTranslations (expectedKind : String) (labelStx : TSyntax `ident)
    (rawItems : Array (TSyntax `term × Syntax × Syntax))
    (elaboratePayload : Language → Syntax → Syntax → CommandElabM Json) : CommandElabM Unit := whenPageBuild do
  let env ← getEnv
  let label := labelStx.getId.eraseMacroScopes
  let labelStr := label.toString (escape := false)
  let some target := (allPageComponents env ++ allStageComponents env).find? (·.label == some label)
    | throwErrorAt labelStx s!"unknown i18n label '{labelStr}'"
  unless target.kind == expectedKind do
    throwErrorAt labelStx s!"i18n label '{labelStr}' belongs to a {target.kind} component, not {expectedKind}"
  let existingLangs := (allI18nEntries env).foldl (init := (#[] : Array String)) fun acc entry =>
    if entry.label == label then
      entry.translations.foldl (fun acc t => acc.push t.lang.code) acc
    else acc
  let mut seenLangs := existingLangs
  let mut translations : Array I18nTranslation := #[]
  for (langStx, bodyStx, entryStx) in rawItems do
    let lang ← liftCoreM <| InfoCodec.decode (α := Language) langStx
    if seenLangs.contains lang.code then
      throwErrorAt langStx s!"duplicate i18n language '{lang.code}' for label '{labelStr}'"
    seenLangs := seenLangs.push lang.code
    let payload ← elaboratePayload lang bodyStx entryStx
    translations := translations.push { lang, payload }
  let entry : I18nEntry := {
    kind := expectedKind
    label
    translations
  }
  setEnv (i18nEntryExt.addEntry (← getEnv) entry)

/-- Read `name := value, ...` from a field translation body. -/
def i18nFieldAssignments (fields : Syntax) : CommandElabM (Array (String × TSyntax `term)) := do
  let mut result := #[]
  for item in fields[1].getSepArgs do
    match item with
    | `(i18nFieldAssign| $key:ident := $value:term) =>
        let name := key.getId.eraseMacroScopes.toString
        if result.any (·.1 == name) then
          throwErrorAt key s!"duplicate translated field '{name}'"
        result := result.push (name, value)
    | _ => throwErrorAt item "invalid translated field"
  return result

/-- Read a translated field whose value must be a string literal. -/
def i18nStringValue (value : TSyntax `term) : CommandElabM String := do
  let `(term| $text:str) := value
    | throwErrorAt value "translated field must be a string literal"
  return text.getString

private def checkI18nFieldNames (allowed : Array String) (fields : Array (String × TSyntax `term)) :
    CommandElabM Unit := do
  let names := ", ".intercalate allowed.toList
  for (name, value) in fields do
    unless allowed.contains name do
      throwErrorAt value s!"field '{name}' cannot be translated; expected one of {names}"

/-- Shared `add_i18n` path for components whose translations are a set of named fields.
    `elaboratePayload` receives the language and fields and returns the payload fields;
    the language itself is added to the payload. -/
def commitI18nFieldTranslations (kind : String) (labelStx : TSyntax `ident)
    (entries : TSyntax ``i18nFieldEntries) (allowed : Array String)
    (elaboratePayload : Language → Array (String × TSyntax `term) → CommandElabM (Array (String × Json))) :
    CommandElabM Unit := do
  annotateI18nLangs entries.raw
  let items ← unpackI18nEntries entries.raw
  commitI18nTranslations kind labelStx items fun lang fieldsStx _ => do
    let fields ← i18nFieldAssignments fieldsStx
    checkI18nFieldNames allowed fields
    let pairs ← elaboratePayload lang fields
    return Json.mkObj (("lang", toJson lang) :: pairs.toList)

open scoped InfoJson in
/-- Build the `.ProofScript/i18n/<module>.json` document for an `i18n.lean` module. -/
def moduleI18nDocument (env : Environment) (owner : Name) : Option Json := Id.run do
  let entries := moduleI18nEntries env owner
  if entries.isEmpty && owner.getString! != "i18n" then
    return none
  let mut languages : Array String := #[]
  for component in allPageComponents env ++ allStageComponents env do
    if component.label.isSome then
      let code := component.lang.code
      unless languages.contains code do
        languages := languages.push code
  let mut merged : Array (String × Name × Array Json) := #[]
  for entry in entries do
    for t in entry.translations do
      let code := t.lang.code
      unless languages.contains code do
        languages := languages.push code
    let ts := entry.translations.map (·.payload)
    if let some idx := merged.findIdx? (fun (k, l, _) => k == entry.kind && l == entry.label) then
      let (k, l, prev) := merged[idx]!
      merged := merged.set! idx (k, l, prev ++ ts)
    else
      merged := merged.push (entry.kind, entry.label, ts)
  let serializedEntries := merged.map fun (kind, label, translations) =>
    json% {
      kind: $kind,
      label: $(label.toString (escape := false)),
      translations: $translations
    }
  return some <| json% {
    module: $owner,
    languages: $languages,
    entries: $serializedEntries
  }

end ProofScript
