import ProofScript.Page.I18n

open Lean Elab Command
open ProofScript

namespace ProofScript

/-- The optional `"language" =>` prefix of `#page code`. -/
syntax codeLanguage := atomic(str " => ")

private structure CodeComponent where
  language : Option String := none
  content : String
deriving ToJson

private def stripIndent (source : String) : String :=
  let lines := source.splitOn "\n"
  let lines := if lines.head?.any (·.trimAscii.isEmpty) then lines.drop 1 else lines
  let lines := if lines.getLast?.any (·.trimAscii.isEmpty) then lines.dropLast else lines
  let indents := lines.filterMap fun line =>
    if line.trimAscii.isEmpty then none
    else some <| line.toList.takeWhile (· == ' ') |>.length
  let indent := indents.foldl Nat.min (indents.head?.getD 0)
  String.intercalate "\n" <| lines.map fun line => String.ofList (line.toList.drop indent)

/-- An empty language name means no language. -/
private def codeLanguageName (language : TSyntax ``codeLanguage) : Option String :=
  let name := ((language.raw[0]!.isStrLit?).getD "").trimAscii.toString
  if name.isEmpty then none else some name

/-- A standalone code block. The optional `"language" =>` prefix names the language shown on its label. -/
page_component "code" &"code" language?:(codeLanguage)? source:str => do
  let language := language?.bind codeLanguageName
  when_page_build
    commitPageComponent
      (toJson ({ language, content := stripIndent source.getString } : CodeComponent))
      (keepSource := false)

elab "add_i18n " &"code" label:ident entries:i18nFieldEntries : command => do
  commitI18nFieldTranslations "code" label entries #["content"] fun _ fields => do
    let some (_, value) := fields.find? (·.1 == "content") | return #[]
    let content ← i18nStringValue value
    return #[("content", toJson (stripIndent content))]

end ProofScript
