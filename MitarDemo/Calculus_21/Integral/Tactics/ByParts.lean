/-
    «Calculus_21».Integral.Tactics.ByParts
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Tactics.Table


macro "int_by_parts" F:term : tactic => `(tactic|
  focus
    intros
    simp (discharger := auto_side_condition) only [
      autoByParts (F := $F)
    ]
    all_goals try auto_solver
)

example
  : ∫ (fun x ↦ sin x * x ^ 2)
    = prim fun x ↦ - x^2 * cos x + 2 * x * sin x - 2 * cos x
:= by sorry
/- calc
        ∫ (fun x ↦ sin x * x^2)
  _  =  the (fun x ↦ - cos x * x^2 +C) - ∫ (fun x ↦ - cos x * (2 * x))
        := by int_by_parts (fun x ↦ - cos x)
  _  =  the (fun x ↦ - cos x * x^2 +C)
        - (the (fun x ↦ - sin x * (2 * x) +C) - ∫ (fun x ↦ - sin x * 2))
        := by int_by_parts (fun x ↦ - sin x)
  _  =  the (fun x ↦ - cos x * x^2 +C)
        - (the (fun x ↦ - sin x * (2 * x) +C) - the (fun x ↦ 2 * cos x +C))
        := by int_notice
  _  =  the ((fun x ↦ - x^2 * cos x + 2 * x * sin x - 2 * cos x) +C)
         := by admit -/
