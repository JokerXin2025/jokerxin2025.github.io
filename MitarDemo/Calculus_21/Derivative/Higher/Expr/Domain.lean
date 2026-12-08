/-
    «Calculus_21».Derivative.Higher.Expr.Domain
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.MathlibBridge
import «Calculus_21».Derivative.Higher.Expr.Init
import Mathlib.Analysis.Calculus.Deriv.ZPow


/-! # Higher Derivatives with Domain Conditions -/

namespace NthDerivExprRule
variable {n : ℕ} {x : ℝ}

theorem inverse_of_ne_zero (hx : x ≠ 0) :
    D[n] (fun t : ℝ => t⁻¹) x =
      .exists ((-1 : ℝ) ^ n * n.factorial * x ^ (-1 - (n : ℤ))) := by
  sorry

/-- For positive centers, the reciprocal has derivatives of every order. -/
theorem inverse_of_pos (hx : 0 < x) :
    D[n] (fun t : ℝ => t⁻¹) x =
      .exists ((-1 : ℝ) ^ n * n.factorial * x ^ (-1 - (n : ℤ))) :=
  inverse_of_ne_zero (ne_of_gt hx)

theorem logarithm_of_pos (hx : 0 < x) :
    D[n + 1] (fun t : ℝ => Real.log t) x =
      .exists ((-1 : ℝ) ^ n * n.factorial * x ^ (-(n : ℤ) - 1)) := by
  sorry

end NthDerivExprRule
