/-
    «Calculus_21».Prelude.RSequence
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude.Real'


namespace Calculus_21

/-- A real sequence. -/
abbrev RSequence := ℕ → ℝ'

decl_info RSequence {
  names := [ zh => "实数列" ; en => "real sequence" ]
}

-- TODO: remove the «» notation
/-- Exclusive syntax for anonymous RSequences, where the binder is automatically
coerced into `ℝ'`.

Examples:
```lean
#check rseq n ↦ (1 : ℝ') / n
#check rseq n ↦ n ^ (2 : ℝ') + (1 : ℝ')
```
-/
macro "rseq " x:ident " ↦ " «body»:term : term =>
  `((fun $x ↦ let $x : ℝ' := ($x : ℝ); $body : RSequence))

end Calculus_21
