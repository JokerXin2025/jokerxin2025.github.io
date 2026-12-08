/-
    «Calculus_21».Derivative.Higher.Expr.Bridge
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Congr
import «Calculus_21».Derivative.Expr


/-! # Bridges for Higher Derivative Expressions -/

namespace NthDerivValue
variable {m n : ℕ} {F : RFunction} {f : ℝ → ℝ} {x d : ℝ}

theorem eval_eq_nthDiff_map
    (h : isNthDerivableAt n (total f) x)
  : D[n] f x = .exists ((NthDiff n (total f)).map x) := by
  rcases h with ⟨d, hd⟩
  rw [hd.eq_nthDiff_map]
  exact eval_exists_iff.mpr hd

theorem eval_lower_order
    (h : D[n] f x =. .exists d) (hmn : m ≤ n)
  : ∃ e, D[m] f x =. .exists e := by
  rcases (eval_from_exists h).lower_order hmn with ⟨e, he⟩
  exact ⟨e, eval_exists he⟩

theorem toExpr
    (h : NthDeriv n F x d)
  : D[n] F.map x =. .exists d :=
  eval_exists h.total

theorem fromExpr
    (hdom : ∃ δ > 0, Nbho x δ ⊆ F.domain)
    (h : D[n] F.map x =. .exists d)
  : NthDeriv n F x d :=
  (eval_from_exists h).of_total hdom

theorem eval_succ_iff
  : D[n + 1] f x =. .exists d ↔
      isNthDerivableAt n (total f) x ∧
        Deriv (NthDiff n (total f)) x d :=
  eval_polyEq_exists_iff.trans NthDeriv_succ

theorem eval_succ_via_deriv_iff
  : D[n + 1] f x =. .exists d ↔
      isNthDerivableAt n (total f) x ∧
      (∃ δ > 0, Nbhd x δ ⊆ (NthDiff n (total f)).domain) ∧
      D (NthDiff n (total f)).map x =. the d := by
  rw [eval_succ_iff]
  constructor
  · rintro ⟨hlow, hd⟩
    rcases hd.1 with ⟨δ, hδ, hdom⟩
    exact ⟨hlow, ⟨δ, hδ, fun y hy => (hdom hy).1.1.1⟩, hd.toDerivExpr⟩
  · rintro ⟨hlow, hdom, hd⟩
    exact ⟨hlow, Deriv.fromDerivExpr hdom hd⟩

/-- At order one, the two expression systems agree on finite values. -/
theorem eval_one_iff
  : D[1] f x =. .exists d ↔ D f x =. the d := by
  rw [eval_succ_iff]
  constructor
  · intro h
    exact h.2.toDerivExpr
  · intro h
    have hd : Deriv (total f) x d :=
      Deriv.fromDerivExpr ⟨1, zero_lt_one, fun _ _ => trivial⟩ h
    exact ⟨⟨f x, ⟨rfl, trivial⟩⟩, hd⟩

/-- Forget whether a derivative is known not to exist. -/
def toLimitValue : NthDerivValue → LimitValue
| .exists d => .finite d
| .notExists => .unknownLimit
| .unknown => .unknownLimit

end NthDerivValue
