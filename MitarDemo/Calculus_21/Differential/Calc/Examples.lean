/-
    «Calculus_21».Differential.Calc.Examples
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Differential.Calc.Elementary

noncomputable section

namespace DifferentialExamples

open DifferentialNotation

example (a : ℝ) (f g : ℝ → ℝ) :
    diff_at a => f * dx + g * dx ≃ᵈ (f + g) * dx :=
  DifferentialNotation.collect_function_coeff f g

example (a : ℝ) :
    diff_at a => d[fun x => x + x] =. (2 : ℝ) * dx := by
  change DifferentialExpr (fun x : ℝ => x + x) a =.
    (2 : ℝ) * (.dx : DifferentialValue a)
  convert
    (DifferentialExpr.add (f := id) (g := id)
      (a := a) DifferentialExpr.identity DifferentialExpr.identity) using 1
  · rfl
  · norm_num

example (a : ℝ) :
    Deriv (total (fun x : ℝ => x + x)) a 2 := by
  use_diff
  convert
    (DifferentialExpr.add (f := id) (g := id)
      (a := a) DifferentialExpr.identity DifferentialExpr.identity) using 1
  · rfl
  · norm_num

example (a : ℝ) (f : ℝ → ℝ) (c : ℝ)
    (h : DerivExpr f a =. the c) :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) :=
  DifferentialExpr.iff_derivExpr.mpr h

example (a p q : ℝ) :
    (p * (.dx : DifferentialValue a) + q * (.dx : DifferentialValue a)) =.
      (p + q) * (.dx : DifferentialValue a) := by
  diff_simp

end DifferentialExamples
