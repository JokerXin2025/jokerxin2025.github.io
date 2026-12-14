import ProofScript.Page.Core
import ProofScript.Page.I18n
import ProofScript.Core.ProofText

open Lean Elab Command
open ProofScript


private syntax titleSub := &"sub"

structure TitleComponent where
  level : Nat
  content : Array ProofText.Inline
deriving ToJson

/-- A page title with an optional label and ProofText inline formatting.
    Each `sub` before `title` increases the title level by one, without a depth limit. -/
page_component "title" subs:titleSub* &"title" body:ProofText.proofTextBody => do
  when_page_build
    let (_, content) ← ProofText.parseInlineSyntax body.raw
    let value : TitleComponent := { level := subs.size + 1, content }
    commitPageComponent (toJson value) (keepSource := false)

elab "add_i18n " &"title" label:ident entries:i18nProofTextEntries : command => do
  annotateI18nLangs entries.raw
  let items ← unpackI18nEntries entries.raw
  commitI18nTranslations "title" label items fun lang bodyStx _ => do
    let (_, content) ← ProofText.parseInlineSyntax bodyStx
    return json% {
      lang: $lang,
      content: $content
    }

#page title { Example }
