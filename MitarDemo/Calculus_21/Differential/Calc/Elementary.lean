/-
    «Calculus_21».Differential.Calc.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Differential.Calc.Rules

noncomputable section

namespace DifferentialExpr
variable {a C : ℝ}

theorem constant : DifferentialExpr (fun _ => C) a =.
    (0 : ℝ) * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Constant

theorem identity : DifferentialExpr id a =.
    (1 : ℝ) * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Identity

theorem exp : DifferentialExpr Real.exp a =.
    Real.exp a * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Exp

theorem sin : DifferentialExpr Real.sin a =.
    Real.cos a * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Sin

theorem cos : DifferentialExpr Real.cos a =.
    (-Real.sin a) * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Cos

theorem sinh : DifferentialExpr Real.sinh a =.
    Real.cosh a * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Sinh

theorem cosh : DifferentialExpr Real.cosh a =.
    Real.sinh a * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Cosh

theorem ln (h : 0 < a) : DifferentialExpr Real.log a =.
    a⁻¹ * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr (DerivExprRule.Ln h)

theorem sqrt (h : 0 < a) : DifferentialExpr Real.sqrt a =.
    (2 * √a)⁻¹ * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr (DerivExprRule.Sqrt h)

theorem tan (h : Real.cos a ≠ 0) : DifferentialExpr Real.tan a =.
    sec a ^ 2 * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr (DerivExprRule.Tan h)

theorem arctan : DifferentialExpr Real.arctan a =.
    (1 + a ^ 2)⁻¹ * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Arctan

theorem expow {b : ℝ} (hb : 0 < b) :
    DifferentialExpr (b ^ ·) a =.
      (Real.log b * b ^ a) * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr (DerivExprRule.Expow hb)

theorem logBase {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (ha : 0 < a) :
    DifferentialExpr (log b) a =.
      (Real.log b * a)⁻¹ * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr (DerivExprRule.Log ⟨ha, hb, hb1⟩)

theorem tanh : DifferentialExpr Real.tanh a =.
    sech a ^ 2 * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr DerivExprRule.Tanh

end DifferentialExpr
