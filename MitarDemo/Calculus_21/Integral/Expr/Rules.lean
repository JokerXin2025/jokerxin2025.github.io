/-
    «Calculus_21».Integral.Expr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Expr.Algebra


namespace IntegralExprRule
variable {f g : ℝ → ℝ} {a b k : ℝ}

theorem empty
  : ∫_[a,a] f = the 0
:= IntegralExpr.pe_finite_iff.mpr (Integral.same _ _)

theorem Constant
  : ∫_[a,b] (fun _ ↦ k) = the (k * (b - a))
:= IntegralExpr.pe_finite_iff.mpr (Integral.const k a b)

theorem reverse
  : ∫_[b,a] f = - ∫_[a,b] f
:= sorry

theorem neg
  : ∫_[a,b] (-f) = - ∫_[a,b] f
:= sorry

theorem smul
  : ∫_[a,b] (k • f) = the k * ∫_[a,b] f
:= sorry

theorem add
  : ∫_[a,b] (f + g) =. ∫_[a,b] f + ∫_[a,b] g
:= sorry

theorem sub
  : ∫_[a,b] (f - g) =. ∫_[a,b] f - ∫_[a,b] g
:= sorry

end IntegralExprRule
