import ProofScript.Page.Core
import ProofScript.Page.I18n
import ProofScript.Output.Path

open Lean Elab Command
open ProofScript


private structure SVGComponent where
  title? : Option String := none
  svg : Json
deriving ToJson

private def checkSVGMarkup (ref : Syntax) (markup : String) : CommandElabM Unit :=
  unless markup.trimAscii.toString.startsWith "<" do
    throwErrorAt ref "#page svg requires SVG markup"

page_component "svg" &"svg" titleOpt?:(componentTitle)? code:str => do
  when_page_build do
    checkSVGMarkup code.raw code.getString
    let content := code.getString
    let svg := textResourceDescriptor "svg" "svg" "image/svg+xml" content
    let value : SVGComponent := { title? := componentTitleText titleOpt?, svg }
    let (env, _) := recordTextResource (← getEnv) "svg" "svg" "image/svg+xml" content
    setEnv env
    commitPageComponent (toJson value)

elab "add_i18n " &"svg" label:ident entries:i18nFieldEntries : command => do
  commitI18nFieldTranslations "svg" label entries #["title", "svg"] fun _ fields => do
    let mut payload : Array (String × Json) := #[]
    for (name, value) in fields do
      let text ← i18nStringValue value
      if name == "svg" then
        checkSVGMarkup value.raw text
        payload := payload.push ("svg", toJson text)
      else
        payload := payload.push ("title", toJson text)
    return payload
