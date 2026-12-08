/-
    «Calculus_21».Derivative.Higher.Expr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Algebra
import «Calculus_21».Derivative.Higher.Expr.Bridge
import «Calculus_21».Derivative.Higher.Rules


/-! # Calculation Rules for Higher Derivative Expressions -/

namespace NthDerivExprRule
variable {n : ℕ} {f g : ℝ → ℝ} {x₀ k : ℝ}

theorem neg
  : D[n] (-f) x₀ = - D[n] f x₀
:= sorry

theorem smul
  : D[n] (k • f) x₀ = k • D[n] f x₀
:= sorry

theorem add
  : D[n] (f + g) x₀ =. D[n] f x + D[n] g x₀
:= sorry

theorem sub
  : D[n] (f - g) x₀ =. D[n] f x - D[n] g x₀
:= sorry

end NthDerivExprRule
