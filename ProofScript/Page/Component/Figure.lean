import ProofScript.Page.I18n

open Lean Elab Command
open ProofScript


private structure FigureComponent where
  title? : Option String := none
  path : String
  extension : String
deriving ToJson

/-- Validate a relative figure resource path and return it with its extension. -/
private def figureResource (ref : Syntax) (pathValue : String) : CommandElabM (String × String) := do
  let filePath := System.FilePath.mk pathValue
  if filePath.isAbsolute then
    throwErrorAt ref "#page figure requires a relative resource path"
  let some extension := filePath.extension
    | throwErrorAt ref "#page figure resource path must include a file extension"
  return (pathValue, extension)

page_component "figure" &"figure" titleOpt?:(componentTitle)? path:str => do
  when_page_build
    let (pathValue, extension) ← figureResource path.raw path.getString
    let value : FigureComponent := { title? := componentTitleText titleOpt?, path := pathValue, extension }
    commitPageComponent (toJson value) (keepSource := false)

elab "add_i18n " &"figure" label:ident entries:i18nFieldEntries : command => do
  commitI18nFieldTranslations "figure" label entries #["title"] fun _ fields => do
    let mut payload : Array (String × Json) := #[]
    for (name, value) in fields do
      payload := payload.push (name, toJson (← i18nStringValue value))
    return payload
