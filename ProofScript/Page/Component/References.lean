import ProofScript.Core.References
import ProofScript.Page.Core

open Lean
open ProofScript


page_component "references" &"references" => do
  when_page_build
    let references := (← getTheoremRefs).toArray
    let requests : InfoRequests := { decls := references.map (·.name) }
    commitPageComponent (toJson references) requests (keepSource := false)
    clearTheoremRefs
