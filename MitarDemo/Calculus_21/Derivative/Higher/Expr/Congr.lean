/-
    «Calculus_21».Derivative.Higher.Expr.Congr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Init
import «Calculus_21».Derivative.Higher.Congr


/-! # Congruence of Higher Derivative Expressions -/

namespace NthDerivValue
variable {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}

/-- Equality on a neighborhood including the center preserves every order,
    including zero. -/
theorem local_congr
    (h : ∃ δ > 0, ∀ y ∈ Nbho x δ, f y = g y)
  : D[n] f x = D[n] g x := by
  classical
  by_cases hf : isNthDerivableAt n (total f) x
  · rcases hf with ⟨d, hd⟩
    have hg : NthDeriv n (total g) x d :=
      NthDeriv.local_congr hd h
        ⟨1, zero_lt_one, fun _ _ => trivial⟩
        ⟨1, zero_lt_one, fun _ _ => trivial⟩
    rw [eval_exists_iff.mpr hd, eval_exists_iff.mpr hg]
  · have hg : ¬ isNthDerivableAt n (total g) x := by
      rintro ⟨d, hd⟩
      exact hf ⟨d, NthDeriv.local_congr hd
        (by rcases h with ⟨δ, hδ, heq⟩
            exact ⟨δ, hδ, fun y hy => (heq y hy).symm⟩)
        ⟨1, zero_lt_one, fun _ _ => trivial⟩
        ⟨1, zero_lt_one, fun _ _ => trivial⟩⟩
    rw [eval_notExists_iff.mpr hf, eval_notExists_iff.mpr hg]

theorem congr (h : f = g) : D[n] f x = D[n] g x := by
  subst g
  rfl

theorem congr_fun (h : ∀ y, f y = g y) : D[n] f x = D[n] g x := by
  apply local_congr
  exact ⟨1, zero_lt_one, fun y _ => h y⟩

end NthDerivValue
