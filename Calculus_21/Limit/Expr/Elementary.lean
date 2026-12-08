/-
    «Calculus_21».Limit.Expr.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs
import «Calculus_21».Limit.Continuity.Elementary

open Calculus_21


local macro "limit_side_condition" : tactic => `(tactic|
  first
  | exact by grind
  | assumption
  | grind
)

local macro "deriving_from_continuity" thm:term : term => `(term| by
  sorry
  /-
  apply FuncLimit.toExpr
  first
  | exact $thm ⟨_, by limit_side_condition⟩
  | exact $thm _ (by assumption)
  | exact $thm _ ⟨_, by limit_side_condition⟩
  -/
)

open Lean Elab Term in
local elab "deriving_from_funclimit" : term => do
  let some current ← getDeclName?
  | throwError "error: expected a name"
  let .str parent last := current
  | throwError "error: expected a name with at least two components"
  let .str grandparent _ := parent
  | throwError "error: expected a name with at least two components"
  let thm := mkIdent <| (grandparent.str "FuncLimitExprRule").str last
  let proof ← `(term| by
    apply PolyCalc.eq_of_pe (PolySystemWithProperCtor.ctor_isProper _)
    apply PolyCalc.pe_of_eip (PolySystemWithProperCtor.ctor_isProper _)
    calc
      _ =? _ := by first
        | exact FuncLimitExpr.toLeft _
        | exact FuncLimitExpr.toRight _
      _ = the _ := by first
        | exact $thm
        | exact $thm (by trivial)
        | exact $thm (by trivial) (by trivial)
  )
  elabTerm proof none

/-! # Elementary Sequence Limit Expressions -/

namespace SeqLimitExprRule

/-
#page lemma const
  : limₙ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Constant"]
}

#page lemma ident
  : limₙ (rfun n ↦ ↑n) = +∞
:= sorry

theorem_info Identity {
  -- name := "Identity sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Identity"]
}

#page lemma Abs
  : limₙ (rfun k ↦ |k|) = +∞
:= sorry

theorem_info Abs {
  -- name := "Absolute value sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Abs"]
}

#page lemma Sqrt
  : limₙ (rfun k ↦ √k) = +∞
:= sorry

theorem_info Sqrt {
  -- name := "Square root sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Sqrt"]
}

#page lemma Power_pos (a : {x : ℝ // x > 0})
  : limₙ (rfun k ↦ k ^ (a : ℝ)) = +∞
:= sorry

theorem_info Power_pos {
  -- name := "Power sequence's limit expression when `a > 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power"]
}

#page lemma Power_zero (a : {x : ℝ // x = 0})
  : limₙ (rfun k : ℕ ↦ pow (a : ℝ) (k : ℝ)) = the 1
:= sorry

theorem_info Power_zero {
  -- name := "Power sequence's limit expression when `a = 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power"]
}

#page lemma Power_neg (a : {x : ℝ // x < 0})
  : limₙ (rfun k : ℕ ↦ pow (a : ℝ) (k : ℝ)) = the 0
:= sorry

theorem_info Power_neg {
  -- name := "Power sequence's limit expression when `a < 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power"]
}

#page lemma Power_ℤ_pos
    (h_n : n > 0)
  : limₙ (rfun k : ℕ ↦ ZPower n (k : ℝ)) = +∞
:= sorry

theorem_info Power_ℤ_pos {
  -- name := "Integer power sequence's limit expression when `n > 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power_ℤ"]
}

#page lemma Power_ℤ_zero
    (h_n : n = 0)
  : limₙ (rfun k : ℕ ↦ ZPower n (k : ℝ)) = the 1
:= sorry

theorem_info Power_ℤ_zero {
  -- name := "Integer power sequence's limit expression when `n = 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power_ℤ"]
}

#page lemma Power_ℤ_neg
    (h_n : n < 0)
  : limₙ (rfun k : ℕ ↦ ZPower n (k : ℝ)) = the 0
:= sorry

theorem_info Power_ℤ_neg {
  -- name := "Integer power sequence's limit expression when `n < 0`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Power_ℤ"]
}

#page lemma Exp
  : limₙ (rfun k : ℕ ↦ Exp (k : ℝ)) = +∞
:= sorry

theorem_info exp {
  -- name := "Natural exponential sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Exp"]
}

#page lemma Expow_gt_one (a : {x : ℝ // x > 1})
  : limₙ (rfun k ↦ (a : ℝ) ^ k) = +∞
:= sorry

theorem_info Expow_gt_one {
  -- name := "Exponential sequence's limit expression when `a > 1`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Expow"]
}

#page lemma Expow_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : limₙ (rfun k ↦ (a : ℝ) ^ k) = the 0
:= sorry

theorem_info Expow_lt_one {
  -- name := "Exponential sequence's limit expression when `0 < a < 1`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Expow"]
}

#page lemma Ln
  : limₙ (rfun k ↦ Log k) = +∞
:= sorry

theorem_info log {
  -- name := "Natural logarithm sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Ln"]
}

#page lemma Log_gt_one (a : {x : ℝ // x > 1})
  : limₙ (rfun k ↦ Log ⟨a, by grind⟩ k) = +∞
:= sorry

theorem_info Log_gt_one {
  -- name := "Logarithm sequence's limit expression when `a > 1`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Log"]
}

#page lemma Log_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : limₙ (rfun k ↦ Log ⟨a, by grind⟩ k) = -∞
:= sorry

theorem_info Log_lt_one {
  -- name := "Logarithm sequence's limit expression when `0 < a < 1`",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Log"]
}

#page lemma Sin
  : limₙ (rfun k ↦ Sin k) = diverg
:= sorry

theorem_info sin {
  -- name := "Sine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Sin"]
}

#page lemma Cos
  : limₙ (rfun k ↦ Cos k) = diverg
:= sorry

theorem_info cos {
  -- name := "Cosine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Cos"]
}

#page lemma Tan
  : limₙ (rfun k ↦ Tan k) = diverg
:= sorry

theorem_info tan {
  -- name := "Tangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Tan"]
}

#page lemma Cot
  : limₙ (rfun k ↦ Cot k) = diverg
:= sorry

theorem_info cot {
  -- name := "Cotangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Cot"]
}

#page lemma Sec
  : limₙ (rfun k ↦ Sec k) = diverg
:= sorry

theorem_info sec {
  -- name := "Secant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Sec"]
}

#page lemma Csc
  : limₙ (rfun k ↦ Csc k) = diverg
:= sorry

theorem_info csc {
  -- name := "Cosecant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Csc"]
}

#page lemma Sinh
  : limₙ (rfun k ↦ Sinh k) = +∞
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Sinh"]
}

#page lemma Cosh
  : limₙ (rfun k ↦ Cosh k) = +∞
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Cosh"]
}

#page lemma Tanh
  : limₙ (rfun k ↦ Tanh k) = the 1
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Tanh"]
}

#page lemma Coth
  : limₙ (rfun k ↦ Coth k) = the 1
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Coth"]
}

#page lemma Sech
  : limₙ (rfun k ↦ Sech k) = the 0
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Sech"]
}

#page lemma Csch
  : limₙ (rfun k ↦ Csch k) = the 0
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Csch"]
}

#page lemma Arcsin
  : limₙ (rfun k ↦ Arcsin k) = the (π / 2)
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arcsin"]
}

#page lemma Arccos
  : limₙ (rfun k ↦ Arccos k) = the 0
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arccos"]
}

#page lemma Arctan
  : limₙ (rfun k ↦ Arctan k) = the (π / 2)
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arctan"]
}

#page lemma Arccot
  : limₙ (rfun k ↦ arccot k) = the 0
:= sorry

theorem_info Arccot {
  -- name := "Arc-cotangent sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arccot"]
}

#page lemma Arcsec
  : limₙ (rfun k ↦ arcsec k) = the (π / 2)
:= sorry

theorem_info Arcsec {
  -- name := "Arc-secant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arcsec"]
}

#page lemma Arccsc
  : limₙ (rfun k ↦ arccsc k) = the 0
:= sorry

theorem_info Arccsc {
  -- name := "Arc-cosecant sequence's limit expression",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Arccsc"]
}

theorem CompSV {u₀ : ℝ} {f : ℝ → ℝ} {g : ℕ → ℝ}
    (h_f_cont : lim u₀ f = the (f u₀))
  : limₙ g = the u₀ → limₙ (f ∘ g) = the (f u₀)
:= sorry

theorem_info CompSV {
  -- name := "Sequence limit composition expression with a continuous outer function",
  -- tags := ["_ExprRule_", "SeqLimitExpr", "Comp"]
}
-/

end SeqLimitExprRule

/-! # Elementary Function Limit Expressions -/

namespace FuncLimitExprRule
variable {x₀ : ℝ}

#page lemma const (C : ℝ)
  : lim x₀ (Const C) = the C
:= deriving_from_continuity Continuity.const C

theorem_info const {
  -- name := "Constant function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Constant"]
}

#page lemma ident
  : lim x₀ Ident = the x₀
:= deriving_from_continuity Continuity.ident

theorem_info ident {
  -- name := "Identity function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Identity"]
}

#page lemma abs
  : lim x₀ Abs = the |x₀|
:= deriving_from_continuity Continuity.abs

theorem_info abs {
  -- name := "Absolute value function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Abs"]
}

#page lemma sqrt
    (h_x₀ : x₀ > 0)
  : lim x₀ (rfun x ↦ Real'.sqrt x) = the √x₀
:= deriving_from_continuity Continuity.sqrt

theorem_info sqrt {
  -- name := "Square root function's limit expression at `x₀ > 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sqrt"]
}

#page lemma sqrt_diverg
    (h_x₀ : x₀ ≤ 0)
  : lim x₀ (rfun x ↦ Real'.sqrt x) = diverg
:= sorry

theorem_info sqrt_diverg {
  -- name := "Square root function's limit expression at `x₀ ≤ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sqrt"]
}

#page lemma power (a : ℝ) (_ : a > 0)
    (h_x₀ : x₀ > 0)
  : lim x₀ (rfun x ↦ x ^ (a : ℝ')) = the (x₀ ^ a)
:= deriving_from_continuity Continuity.power a

theorem_info power {
  -- name := "Power function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Power"]
}

#page lemma power_diverg (a : {x : ℝ // x > 0})
    (h_x₀ : x₀ ≤ 0)
  : lim x₀ (Power a) = diverg
:= sorry

theorem_info power_diverg {
  -- name := "Power function's limit expression outside its domain",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Power"]
}

#page lemma exp
  : lim x₀ (rfun x ↦ ↑exp1 ^ x) = the (exp1 ^ x₀)
:= deriving_from_continuity Continuity.exp

theorem_info exp {
  -- name := "Natural exponential function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Exp"]
}

#page lemma expb (a : ℝ) (_ : a > 0)
  : lim x₀ (Expb a) = the (a ^ x₀)
:= deriving_from_continuity Continuity.expb

theorem_info expb {
  -- name := "Exponential function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Expow"]
}

#page lemma log
    (h_x₀ : x₀ > 0)
  : lim x₀ (rfun x ↦ Real'.log x) = the (Real.log x₀)
:= deriving_from_continuity Continuity.ln

theorem_info log {
  -- name := "Natural logarithm function's limit expression at `x₀ > 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Ln"]
}

#page lemma logb (a : ℝ) (_ : a > 0 ∧ a ≠ 1)
    (h_x₀ : x₀ > 0)
  : lim x₀ (Logb a) = the (Real.logb a x₀)
:= deriving_from_continuity Continuity.log

theorem_info log {
  -- name := "Logarithm function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Log"]
}

#page lemma sin
  : lim x₀ Sin = the (Real.sin x₀)
:= deriving_from_continuity Continuity.sin

theorem_info sin {
  -- name := "Sine function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sin"]
}

#page lemma cos
  : lim x₀ Cos = the (Real.cos x₀)
:= deriving_from_continuity Continuity.cos

theorem_info cos {
  -- name := "Cosine function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Cos"]
}

#page lemma tan
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim x₀ Tan = the (Real.tan x₀)
:= deriving_from_continuity Continuity.tan

theorem_info tan {
  -- name := "Tangent function's limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Tan"]
}

#page lemma tan_infty
    (h_x₀ : Real.cos x₀ = 0)
  : lim x₀ Tan = ∞
:= sorry

theorem_info tan_infty {
  -- name := "Tangent function's limit expression at `cos x₀ = 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Tan"]
}

#page lemma cot
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim x₀ Cot = the (Real.cot x₀)
:= deriving_from_continuity Continuity.cot

theorem_info cot {
  -- name := "Cotangent function's limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Cot"]
}

#page lemma cot_infty
    (h_x₀ : Real.sin x₀ = 0)
  : lim x₀ Cot = ∞
:= sorry

theorem_info cot_infty {
  -- name := "Cotangent function's limit expression at `sin x₀ = 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Cot"]
}

#page lemma sec
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim x₀ Sec = the (Real.sec x₀)
:= deriving_from_continuity Continuity.sec

theorem_info sec {
  -- name := "Secant function's limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sec"]
}

#page lemma sec_infty
    (h_x₀ : Real.cos x₀ = 0)
  : lim x₀ Sec = ∞
:= sorry

theorem_info sec_infty {
  -- name := "Secant function's limit expression at `cos x₀ = 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sec"]
}

#page lemma csc
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim x₀ Csc = the (Real.csc x₀)
:= deriving_from_continuity Continuity.csc

theorem_info csc {
  -- name := "Cosecant function's limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Csc"]
}

#page lemma csc_infty
    (h_x₀ : Real.sin x₀ = 0)
  : lim x₀ Csc = ∞
:= sorry

theorem_info csc_infty {
  -- name := "Cosecant function's limit expression at `sin x₀ = 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Csc"]
}

#page lemma sinh
  : lim x₀ Sinh = the (Real.sinh x₀)
:= deriving_from_continuity Continuity.sinh

theorem_info sinh {
  -- name := "Hyperbolic sine function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim x₀ Cosh = the (Real.cosh x₀)
:= deriving_from_continuity Continuity.cosh

theorem_info cosh {
  -- name := "Hyperbolic cosine function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim x₀ Tanh = the (Real.tanh x₀)
:= deriving_from_continuity Continuity.tanh

theorem_info tanh {
  -- name := "Hyperbolic tangent function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Tanh"]
}

#page lemma coth
    (h_x₀ : x₀ ≠ 0)
  : lim x₀ Coth = the (Real.coth x₀)
:= deriving_from_continuity Continuity.coth

theorem_info coth {
  -- name := "Hyperbolic cotangent function's limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Coth"]
}

#page lemma coth_zero
  : lim 0 Coth = ∞
:= sorry

theorem_info coth_zero {
  -- name := "Hyperbolic cotangent function's limit expression at `0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Coth"]
}

#page lemma sech
  : lim x₀ Sech = the (Real.sech x₀)
:= deriving_from_continuity Continuity.sech

theorem_info sech {
  -- name := "Hyperbolic secant function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Sech"]
}

#page lemma csch
    (h_x₀ : x₀ ≠ 0)
  : lim x₀ Csch = the (Real.csch x₀)
:= deriving_from_continuity Continuity.csch

theorem_info csch {
  -- name := "Hyperbolic cosecant function's limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Csch"]
}

#page lemma csch_zero
  : lim 0 Csch = ∞
:= sorry

theorem_info csch_zero {
  -- name := "Hyperbolic cosecant function's limit expression at `0`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Csch"]
}

#page lemma arcsin
    (h_x₀ : x₀ > -1 ∧ x₀ < 1)
  : lim x₀ Arcsin = the (Real.arcsin x₀)
:= deriving_from_continuity Continuity.arcsin

theorem_info arcsin {
  -- name := "Arc-sine function's limit expression at `x₀ > -1 ∧ x₀ < 1`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arcsin"]
}

#page lemma arccos
    (h_x₀ : x₀ > -1 ∧ x₀ < 1)
  : lim x₀ Arccos = the (Real.arccos x₀)
:= deriving_from_continuity Continuity.arccos

theorem_info arccos {
  -- name := "Arc-cosine function's limit expression at `x₀ > -1 ∧ x₀ < 1`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim x₀ Arctan = the (Real.arctan x₀)
:= deriving_from_continuity Continuity.arctan

theorem_info arctan {
  -- name := "Arc-tangent function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim x₀ Arccot = the (Real.arccot x₀)
:= deriving_from_continuity Continuity.arccot

theorem_info arccot {
  -- name := "Arc-cotangent function's limit expression",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arccot"]
}

#page lemma arcsec
    (h_x₀ : x₀ < -1 ∨ x₀ > 1)
  : lim x₀ Arcsec = the (Real.arcsec x₀)
:= deriving_from_continuity Continuity.arcsec

theorem_info arcsec {
  -- name := "Arc-secant function's limit expression at `x₀ < -1 ∨ x₀ > 1`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arcsec"]
}

#page lemma arccsc
    (h_x₀ : x₀ < -1 ∨ x₀ > 1)
  : lim x₀ Arccsc = the (Real.arccsc x₀)
:= deriving_from_continuity Continuity.arccsc

theorem_info arccsc {
  -- name := "Arc-cosecant function's limit expression at `x₀ < -1 ∨ x₀ > 1`",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Arccsc"]
}

/-
theorem compSV {x₀ u₀ : ℝ} {f g : ℝ → ℝ}
    (h_f_cont : lim u₀ f = the (f u₀))
  : lim x₀ g = the u₀ → lim x₀ (f ∘ g) = the (f u₀)
:= sorry

theorem_info compSV {
  -- name := "Function limit composition expression with a continuous outer function",
  -- tags := ["_ExprRule_", "FuncLimitExpr", "Comp"]
}
-/

end FuncLimitExprRule

/-! # Elementary Left Limit Expressions -/

namespace LeftLimitExprRule
variable {x₀ : ℝ}

#page lemma const (C : ℝ)
  : lim₋ x₀ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Constant"]
}

#page lemma ident
  : lim₋ x₀ Ident = the x₀
:= sorry

theorem_info ident {
  -- name := "Identity function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Identity"]
}

#page lemma abs
  : lim₋ x₀ Abs = the |x₀|
:= sorry

theorem_info abs {
  -- name := "Absolute value function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Abs"]
}

#page lemma sqrt
    (h_x₀ : x₀ > 0)
  : lim₋ x₀ Sqrt = the √x₀
:= sorry

theorem_info sqrt {
  -- name := "Square root function's left limit expression at `x₀ > 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sqrt"]
}

#page lemma sqrt_diverg
    (h_x₀ : x₀ ≤ 0)
  : lim₋ x₀ Sqrt = diverg
:= sorry

theorem_info sqrt_diverg {
  -- name := "Square root function's left limit expression at `x₀ ≤ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sqrt"]
}

#page lemma power (a : ℝ) (_ : a > 0)
    (h_x₀ : x₀ > 0)
  : lim₋ x₀ (Power a) = the (x₀ ^ a)
:= sorry

theorem_info power {
  -- name := "Power function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Power"]
}

#page lemma power_diverg (a : {x : ℝ // x > 0})
    (h_x₀ : x₀ ≤ 0)
  : lim₋ x₀ (Power a) = diverg
:= sorry

theorem_info power_diverg {
  -- name := "Power function's left limit expression outside its domain",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Power"]
}

#page lemma exp
  : lim₋ x₀ Exp = the (exp1 ^ x₀)
:= sorry

theorem_info exp {
  -- name := "Natural exponential function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Exp"]
}

#page lemma expb (a : ℝ) (_ : a > 0)
  : lim₋ x₀ (Expb a) = the (a ^ x₀)
:= sorry

theorem_info expb {
  -- name := "Exponential function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Expow"]
}

#page lemma ln
    (h_x₀ : x₀ > 0)
  : lim₋ x₀ Log = the (Real.log x₀)
:= sorry

theorem_info ln {
  -- name := "Natural logarithm function's left limit expression at `x₀ > 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Ln"]
}

#page lemma log (a : {x : ℝ // x > 0 ∧ x ≠ 1})
    (h_x₀ : x₀ > 0)
  : lim₋ x₀ (Logb a) = the (Real.logb a x₀)
:= sorry

theorem_info log {
  -- name := "Logarithm function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Log"]
}

#page lemma sin
  : lim₋ x₀ Sin = the (Real.sin x₀)
:= sorry

theorem_info sin {
  -- name := "Sine function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sin"]
}

#page lemma cos
  : lim₋ x₀ Cos = the (Real.cos x₀)
:= sorry

theorem_info cos {
  -- name := "Cosine function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Cos"]
}

#page lemma tan
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim₋ x₀ Tan = the (Real.tan x₀)
:= sorry

theorem_info tan {
  -- name := "Tangent function's left limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Tan"]
}

#page lemma tan_infty
    (h_x₀ : Real.cos x₀ = 0)
  : lim₋ x₀ Tan = +∞
:= sorry

theorem_info tan_infty {
  -- name := "Tangent function's left limit expression at `cos x₀ = 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Tan"]
}

#page lemma cot
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim₋ x₀ Cot = the (Real.cot x₀)
:= sorry

theorem_info cot {
  -- name := "Cotangent function's left limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Cot"]
}

#page lemma cot_infty
    (h_x₀ : Real.sin x₀ = 0)
  : lim₋ x₀ Cot = -∞
:= sorry

theorem_info cot_infty {
  -- name := "Cotangent function's left limit expression at `sin x₀ = 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Cot"]
}

#page lemma sec
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim₋ x₀ Sec = the (Real.sec x₀)
:= sorry

theorem_info sec {
  -- name := "Secant function's left limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sec"]
}

#page lemma sec_posInfty
    (h_x₀ : Real.cos x₀ = 0 ∧ Real.sin x₀ > 0)
  : lim₋ x₀ Sec = +∞
:= sorry

theorem_info sec_posInfty {
  -- name := "Secant function's left limit expression at `cos x₀ = 0 ∧ Sin x₀ > 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sec"]
}

#page lemma sec_negInfty
    (h_x₀ : Real.cos x₀ = 0 ∧ Real.sin x₀ < 0)
  : lim₋ x₀ Sec = -∞
:= sorry

theorem_info sec_negInfty {
  -- name := "Secant function's left limit expression at `cos x₀ = 0 ∧ Sin x₀ < 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sec"]
}

#page lemma csc
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim₋ x₀ Csc = the (Real.csc x₀)
:= sorry

theorem_info csc {
  -- name := "Cosecant function's left limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Csc"]
}

#page lemma csc_posInfty
    (h_x₀ : Real.sin x₀ = 0 ∧ Real.cos x₀ < 0)
  : lim₋ x₀ Csc = +∞
:= sorry

theorem_info csc_posInfty {
  -- name := "Cosecant function's left limit expression at `sin x₀ = 0 ∧ Cos x₀ < 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Csc"]
}

#page lemma csc_negInfty
    (h_x₀ : Real.sin x₀ = 0 ∧ Real.cos x₀ > 0)
  : lim₋ x₀ Csc = -∞
:= sorry

theorem_info csc_negInfty {
  -- name := "Cosecant function's left limit expression at `sin x₀ = 0 ∧ Cos x₀ > 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Csc"]
}

#page lemma sinh
  : lim₋ x₀ Sinh = the (Real.sinh x₀)
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim₋ x₀ Cosh = the (Real.cosh x₀)
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim₋ x₀ Tanh = the (Real.tanh x₀)
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Tanh"]
}

#page lemma coth_zero
  : lim₋ 0 Coth = -∞
:= sorry

theorem_info coth_zero {
  -- name := "Hyperbolic cotangent function's left limit expression at `0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Coth"]
}

#page lemma coth
    (h_x₀ : x₀ ≠ 0)
  : lim₋ x₀ Coth = the (Real.coth x₀)
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent function's left limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Coth"]
}

#page lemma sech
  : lim₋ x₀ Sech = the (Real.sech x₀)
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Sech"]
}

#page lemma csch
    (h_x₀ : x₀ ≠ 0)
  : lim₋ x₀ Csch = the (Real.csch x₀)
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant function's left limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Csch"]
}

#page lemma csch_zero
  : lim₋ 0 Csch = -∞
:= sorry

theorem_info csch_zero {
  -- name := "Hyperbolic cosecant function's left limit expression at `0`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Csch"]
}

#page lemma arcsin
    (h_x₀ : x₀ > -1 ∧ x₀ ≤ 1)
  : lim₋ x₀ Arcsin = the (Real.arcsin x₀)
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine function's left limit expression at `x₀ > -1 ∧ x₀ ≤ 1`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arcsin"]
}

#page lemma arccos
    (h_x₀ : x₀ > -1 ∧ x₀ ≤ 1)
  : lim₋ x₀ Arccos = the (Real.arccos x₀)
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine function's left limit expression at `x₀ > -1 ∧ x₀ ≤ 1`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim₋ x₀ Arctan = the (Real.arctan x₀)
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim₋ x₀ Arccot = the (Real.arccot x₀)
:= sorry

theorem_info arccot {
  -- name := "Arc-cotangent function's left limit expression",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arccot"]
}

#page lemma arcsec
    (h_x₀ : x₀ ≤ -1 ∨ x₀ > 1)
  : lim₋ x₀ Arcsec = the (Real.arcsec x₀)
:= sorry

theorem_info arcsec {
  -- name := "Arc-secant function's left limit expression at `x₀ ≤ -1 ∨ x₀ > 1`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arcsec"]
}

#page lemma arccsc
    (h_x₀ : x₀ ≤ -1 ∨ x₀ > 1)
  : lim₋ x₀ Arccsc = the (Real.arccsc x₀)
:= sorry

theorem_info arccsc {
  -- name := "Arc-cosecant function's left limit expression `x₀ ≤ -1 ∨ x₀ > 1`",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Arccsc"]
}

/-
theorem compSV {x₀ u₀ : ℝ} {f g : ℝ → ℝ}
    (h_f_cont : lim u₀ f = the (f u₀))
  : lim₋ x₀ g = the u₀ → lim₋ x₀ (f ∘ g) = the (f u₀)
:= sorry

theorem_info compSV {
  -- name := "Left limit composition expression with a continuous outer function",
  -- tags := ["_ExprRule_", "LeftLimitExpr", "Comp"]
}
-/

end LeftLimitExprRule

/-! # Elementary Right Limit Expressions -/

namespace RightLimitExprRule
variable {x₀ : ℝ}

#page lemma const (C : ℝ)
  : lim₊ x₀ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Constant"]
}

#page lemma ident
  : lim₊ x₀ Ident = the x₀
:= sorry

theorem_info ident {
  -- name := "Identity function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Identity"]
}

#page lemma abs
  : lim₊ x₀ Abs = the |x₀|
:= sorry

theorem_info abs {
  -- name := "Absolute value function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Abs"]
}

#page lemma sqrt
    (h_x₀ : x₀ ≥ 0)
  : lim₊ x₀ Sqrt = the √x₀
:= sorry

theorem_info sqrt {
  -- name := "Square root function's right limit expression at `x₀ ≥ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sqrt"]
}

#page lemma sqrt_diverg
    (h_x₀ : x₀ < 0)
  : lim₊ x₀ Sqrt = diverg
:= sorry

theorem_info sqrt_diverg {
  -- name := "Square root function's right limit expression at `x₀ < 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sqrt"]
}

#page lemma power (a : ℝ) (_ : a > 0)
    (h_x₀ : x₀ ≥ 0)
  : lim₊ x₀ (Power a) = the (x₀ ^ a)
:= sorry

theorem_info power {
  -- name := "Power function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Power"]
}

#page lemma power_posInfty (a : {x : ℝ // x < 0})
  : lim₊ 0 (Power a) = +∞
:= sorry

theorem_info power_posInfty {
  -- name := "Power function's right limit expression at `0` when `a < 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Power"]
}

#page lemma power_diverg (a : {x : ℝ // x > 0})
    (h_x₀ : x₀ < 0)
  : lim₊ x₀ (Power a) = diverg
:= sorry

theorem_info power_diverg {
  -- name := "Power function's right limit expression outside its domain",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Power"]
}

#page lemma exp
  : lim₊ x₀ Exp = the (exp1 ^ x₀)
:= sorry

theorem_info exp {
  -- name := "Natural exponential function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Exp"]
}

#page lemma expb (a : ℝ) (_ : a > 0)
  : lim₊ x₀ (Expb a) = the (a ^ x₀)
:= sorry

theorem_info expb {
  -- name := "Exponential function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Expow"]
}

#page lemma ln
    (h_x₀ : x₀ > 0)
  : lim₊ x₀ Log = the (Real.log x₀)
:= sorry

theorem_info ln {
  -- name := "Natural logarithm function's right limit expression at `x₀ > 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Ln"]
}

#page lemma ln_zero
  : lim₊ 0 Log = -∞
:= sorry

theorem_info ln_zero {
  -- name := "Natural logarithm function's right limit expression at `0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Ln"]
}

#page lemma logb (a : {x : ℝ // x > 0 ∧ x ≠ 1})
    (h_x₀ : x₀ > 0)
  : lim₊ x₀ (Logb a) = the (Real.logb a x₀)
:= sorry

theorem_info logb {
  -- name := "Logarithm function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Log"]
}

#page lemma log_zero_gt_one (a : {x : ℝ // x > 1})
  : lim₊ 0 (Logb a) = -∞
:= sorry

theorem_info log_zero_gt_one {
  -- name := "Logarithm function's right limit expression at `0` when `a > 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Log"]
}

#page lemma log_zero_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : lim₊ 0 (Logb a) = +∞
:= sorry

theorem_info log_zero_lt_one {
  -- name := "Logarithm function's right limit expression at `0` when `0 < a < 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Log"]
}

#page lemma sin
  : lim₊ x₀ Sin = the (Real.sin x₀)
:= sorry

theorem_info sin {
  -- name := "Sine function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sin"]
}

#page lemma cos
  : lim₊ x₀ Cos = the (Real.cos x₀)
:= sorry

theorem_info cos {
  -- name := "Cosine function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Cos"]
}

#page lemma tan
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim₊ x₀ Tan = the (Real.tan x₀)
:= sorry

theorem_info tan {
  -- name := "Tangent function's right limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Tan"]
}

#page lemma tan_infty
    (h_x₀ : Real.cos x₀ = 0)
  : lim₊ x₀ Tan = -∞
:= sorry

theorem_info tan_infty {
  -- name := "Tangent function's right limit expression at `cos x₀ = 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Tan"]
}

#page lemma cot
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim₊ x₀ Cot = the (Real.cot x₀)
:= sorry

theorem_info cot {
  -- name := "Cotangent function's right limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Cot"]
}

#page lemma cot_infty
    (h_x₀ : Real.sin x₀ = 0)
  : lim₊ x₀ Cot = +∞
:= sorry

theorem_info cot_infty {
  -- name := "Cotangent function's right limit expression at `sin x₀ = 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Cot"]
}

#page lemma sec
    (h_x₀ : Real.cos x₀ ≠ 0)
  : lim₊ x₀ Sec = the (Real.sec x₀)
:= sorry

theorem_info sec {
  -- name := "Secant function's right limit expression at `cos x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sec"]
}

#page lemma sec_posInfty
    (h_x₀ : Real.cos x₀ = 0 ∧ Real.sin x₀ < 0)
  : lim₊ x₀ Sec = +∞
:= sorry

theorem_info sec_posInfty {
  -- name := "Secant function's right limit expression at `cos x₀ = 0 ∧ Sin x₀ < 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sec"]
}

#page lemma sec_negInfty
    (h_x₀ : Real.cos x₀ = 0 ∧ Real.sin x₀ > 0)
  : lim₊ x₀ Sec = -∞
:= sorry

theorem_info sec_negInfty {
  -- name := "Secant function's right limit expression at `cos x₀ = 0 ∧ Sin x₀ > 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sec"]
}

#page lemma csc
    (h_x₀ : Real.sin x₀ ≠ 0)
  : lim₊ x₀ Csc = the (Real.csc x₀)
:= sorry

theorem_info csc {
  -- name := "Cosecant function's right limit expression at `sin x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Csc"]
}

#page lemma csc_posInfty
    (h_x₀ : Real.sin x₀ = 0 ∧ Real.cos x₀ > 0)
  : lim₊ x₀ Csc = +∞
:= sorry

theorem_info csc_posInfty {
  -- name := "Cosecant function's right limit expression at `sin x₀ = 0 ∧ Cos x₀ > 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Csc"]
}

#page lemma csc_negInfty
    (h_x₀ : Real.sin x₀ = 0 ∧ Real.cos x₀ < 0)
  : lim₊ x₀ Csc = -∞
:= sorry

theorem_info csc_negInfty {
  -- name := "Cosecant function's right limit expression at `sin x₀ = 0 ∧ Cos x₀ < 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Csc"]
}

#page lemma sinh
  : lim₊ x₀ Sinh = the (Real.sinh x₀)
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim₊ x₀ Cosh = the (Real.cosh x₀)
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim₊ x₀ Tanh = the (Real.tanh x₀)
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Tanh"]
}

#page lemma coth_zero
  : lim₊ 0 Coth = +∞
:= sorry

theorem_info coth_zero {
  -- name := "Hyperbolic cotangent function's right limit expression at `0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Coth"]
}

#page lemma coth
    (h_x₀ : x₀ ≠ 0)
  : lim₊ x₀ Coth = the (Real.coth x₀)
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent function's right limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Coth"]
}

#page lemma sech
  : lim₊ x₀ Sech = the (Real.sech x₀)
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Sech"]
}

#page lemma csch
    (h_x₀ : x₀ ≠ 0)
  : lim₊ x₀ Csch = the (Real.csch x₀)
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant function's right limit expression at `x₀ ≠ 0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Csch"]
}

#page lemma csch_zero
  : lim₊ 0 Csch = +∞
:= sorry

theorem_info csch_zero {
  -- name := "Hyperbolic cosecant function's right limit expression at `0`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Csch"]
}

#page lemma arcsin
    (h_x₀ : x₀ ≥ -1 ∧ x₀ < 1)
  : lim₊ x₀ Arcsin = the (Real.arcsin x₀)
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine function's right limit expression at `x₀ ≥ -1 ∧ x₀ < 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arcsin"]
}

#page lemma arccos
    (h_x₀ : x₀ ≥ -1 ∧ x₀ < 1)
  : lim₊ x₀ Arccos = the (Real.arccos x₀)
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine function's right limit expression at `x₀ ≥ -1 ∧ x₀ < 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim₊ x₀ Arctan = the (Real.arctan x₀)
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim₊ x₀ Arccot = the (Real.arccot x₀)
:= sorry

theorem_info arccot {
  -- name := "Arc-cotangent function's right limit expression",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arccot"]
}

#page lemma arcsec
    (h_x₀ : x₀ < -1 ∨ x₀ ≥ 1)
  : lim₊ x₀ Arcsec = the (Real.arcsec x₀)
:= sorry

theorem_info arcsec {
  -- name := "Arc-secant function's right limit expression at `x₀ < -1 ∨ x₀ ≥ 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arcsec"]
}

#page lemma arccsc
    (h_x₀ : x₀ < -1 ∨ x₀ ≥ 1)
  : lim₊ x₀ Arccsc = the (Real.arccsc x₀)
:= sorry

theorem_info arccsc {
  -- name := "Arc-cosecant function's right limit expression at `x₀ < -1 ∨ x₀ ≥ 1`",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Arccsc"]
}

/-
theorem compSV {x₀ u₀ : ℝ} {f g : ℝ → ℝ}
    (h_f_cont : lim u₀ f = the (f u₀))
  : lim₊ x₀ g = the u₀ → lim₊ x₀ (f ∘ g) = the (f u₀)
:= sorry

theorem_info compSV {
  -- name := "Right limit composition expression with a continuous outer function",
  -- tags := ["_ExprRule_", "RightLimitExpr", "Comp"]
}
-/

end RightLimitExprRule

/-! # Elementary Limit Expressions at Positive Infinity -/

namespace PosInftyLimitExprRule

#page lemma const (C : ℝ)
  : lim +∞ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Constant"]
}

#page lemma ident
  : lim +∞ Ident = +∞
:= sorry

theorem_info ident {
  -- name := "Identity function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Identity"]
}

#page lemma abs
  : lim +∞ Abs = +∞
:= sorry

theorem_info abs {
  -- name := "Absolute value function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Abs"]
}

#page lemma sqrt
  : lim +∞ Sqrt = +∞
:= sorry

theorem_info sqrt {
  -- name := "Square root function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Sqrt"]
}

#page lemma power_pos (a : {x : ℝ // x > 0})
  : lim +∞ (Power a) = +∞
:= sorry

theorem_info power_pos {
  -- name := "Power function's limit expression at positive infinity when `a > 0`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Power"]
}

#page lemma power_zero (a : {x : ℝ // x = 0})
  : lim +∞ (Power a) = the 1
:= sorry

theorem_info power_zero {
  -- name := "Power function's limit expression at positive infinity when `a = 0`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Power"]
}

#page lemma power_neg (a : {x : ℝ // x < 0})
  : lim +∞ (Power a) = the 0
:= sorry

theorem_info power_neg {
  -- name := "Power function's limit expression at positive infinity when `a < 0`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Power"]
}

#page lemma exp
  : lim +∞ Exp = +∞
:= sorry

theorem_info exp {
  -- name := "Natural exponential function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Exp"]
}

#page lemma expow_gt_one (a : {x : ℝ // x > 1})
  : lim +∞ (Expb a) = +∞
:= sorry

theorem_info expow_gt_one {
  -- name := "Exponential function's limit expression at positive infinity when `a > 1`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Expow"]
}

#page lemma expow_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : lim +∞ (Expb a) = the 0
:= sorry

theorem_info expow_lt_one {
  -- name := "Exponential function's limit expression at positive infinity when `0 < a < 1`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Expow"]
}

#page lemma ln
  : lim +∞ Log = +∞
:= sorry

theorem_info ln {
  -- name := "Natural logarithm function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Ln"]
}

#page lemma log_gt_one (a : {x : ℝ // x > 1})
  : lim +∞ (Logb a) = +∞
:= sorry

theorem_info log_gt_one {
  -- name := "Logarithm function's limit expression at positive infinity when `a > 1`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Log"]
}

#page lemma log_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : lim +∞ (Logb a) = -∞
:= sorry

theorem_info log_lt_one {
  -- name := "Logarithm function's limit expression at positive infinity when `0 < a < 1`",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Log"]
}

#page lemma sin
  : lim +∞ Sin = diverg
:= sorry

theorem_info sin {
  -- name := "Sine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Sin"]
}

#page lemma cos
  : lim +∞ Cos = diverg
:= sorry

theorem_info cos {
  -- name := "Cosine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Cos"]
}

#page lemma tan
  : lim +∞ Tan = diverg
:= sorry

theorem_info tan {
  -- name := "Tangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Tan"]
}

#page lemma cot
  : lim +∞ Cot = diverg
:= sorry

theorem_info cot {
  -- name := "Cotangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Cot"]
}

#page lemma sec
  : lim +∞ Sec = diverg
:= sorry

theorem_info sec {
  -- name := "Secant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Sec"]
}

#page lemma csc
  : lim +∞ Csc = diverg
:= sorry

theorem_info csc {
  -- name := "Cosecant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Csc"]
}

#page lemma sinh
  : lim +∞ Sinh = +∞
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim +∞ Cosh = +∞
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim +∞ Tanh = the 1
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Tanh"]
}

#page lemma coth
  : lim +∞ Coth = the 1
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Coth"]
}

#page lemma sech
  : lim +∞ Sech = the 0
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Sech"]
}

#page lemma csch
  : lim +∞ Csch = the 0
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Csch"]
}

#page lemma arcsin
  : lim +∞ Arcsin = diverg
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arcsin"]
}

#page lemma arccos
  : lim +∞ Arccos = diverg
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim +∞ Arctan = the (π / 2)
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim +∞ Arccot = the 0
:= sorry

theorem_info arccot {
  -- name := "Arc-cotangent function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arccot"]
}

#page lemma arcsec
  : lim +∞ Arcsec = the (π / 2)
:= sorry

theorem_info arcsec {
  -- name := "Arc-secant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arcsec"]
}

#page lemma arccsc
  : lim +∞ Arccsc = the 0
:= sorry

theorem_info arccsc {
  -- name := "Arc-cosecant function's limit expression at positive infinity",
  -- tags := ["_ExprRule_", "PosInftyLimitExpr", "Arccsc"]
}

end PosInftyLimitExprRule

/-! # Elementary Limit Expressions at Negative Infinity -/

namespace NegInftyLimitExprRule

#page lemma const (C : ℝ)
  : lim -∞ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Constant"]
}

#page lemma ident
  : lim -∞ Ident = -∞
:= sorry

theorem_info ident {
  -- name := "Identity function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Identity"]
}

#page lemma abs
  : lim -∞ Abs = +∞
:= sorry

theorem_info abs {
  -- name := "Absolute value function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Abs"]
}

#page lemma sqrt
  : lim -∞ Sqrt = diverg
:= sorry

theorem_info sqrt {
  -- name := "Square root function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Sqrt"]
}

#page lemma power (a : {x : ℝ // x > 0})
  : lim -∞ (Power a) = diverg
:= sorry

theorem_info power {
  -- name := "Power function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Power"]
}

#page lemma exp
  : lim -∞ Exp = the 0
:= sorry

theorem_info exp {
  -- name := "Natural exponential function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Exp"]
}

#page lemma expow_gt_one (a : {x : ℝ // x > 1})
  : lim -∞ (Expb a) = the 0
:= sorry

theorem_info expow_gt_one {
  -- name := "Exponential function's limit expression at negative infinity when `a > 1`",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Expow"]
}

#page lemma expow_lt_one (a : {x : ℝ // 0 < x ∧ x < 1})
  : lim -∞ (Expb a) = +∞
:= sorry

theorem_info expow_lt_one {
  -- name := "Exponential function's limit expression at negative infinity when `0 < a < 1`",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Expow"]
}

#page lemma sin
  : lim -∞ Sin = diverg
:= sorry

theorem_info sin {
  -- name := "Sine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Sin"]
}

#page lemma cos
  : lim -∞ Cos = diverg
:= sorry

theorem_info cos {
  -- name := "Cosine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Cos"]
}

#page lemma tan
  : lim -∞ Tan = diverg
:= sorry

theorem_info tan {
  -- name := "Tangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Tan"]
}

#page lemma cot
  : lim -∞ Cot = diverg
:= sorry

theorem_info cot {
  -- name := "Cotangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Cot"]
}

#page lemma sec
  : lim -∞ Sec = diverg
:= sorry

theorem_info sec {
  -- name := "Secant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Sec"]
}

#page lemma csc
  : lim -∞ Csc = diverg
:= sorry

theorem_info csc {
  -- name := "Cosecant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Csc"]
}

#page lemma sinh
  : lim -∞ Sinh = -∞
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim -∞ Cosh = +∞
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim -∞ Tanh = the (-1)
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Tanh"]
}

#page lemma coth
  : lim -∞ Coth = the (-1)
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Coth"]
}

#page lemma sech
  : lim -∞ Sech = the 0
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Sech"]
}

#page lemma csch
  : lim -∞ Csch = the 0
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Csch"]
}

#page lemma arcsin
  : lim -∞ Arcsin = diverg
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arcsin"]
}

#page lemma arccos
  : lim -∞ Arccos = diverg
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim -∞ Arctan = the (-π / 2)
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim -∞ Arccot = the π
:= sorry

theorem_info arccot {
  -- name := "Arc-cotangent function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arccot"]
}

#page lemma arcsec
  : lim -∞ Arcsec = the (π / 2)
:= sorry

theorem_info arcsec {
  -- name := "Arc-secant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arcsec"]
}

#page lemma arccsc
  : lim -∞ Arccsc = the 0
:= sorry

theorem_info arccsc {
  -- name := "Arc-cosecant function's limit expression at negative infinity",
  -- tags := ["_ExprRule_", "NegInftyLimitExpr", "Arccsc"]
}

end NegInftyLimitExprRule

/-! # Elementary Limit Expressions at Infinity -/

namespace InftyLimitExprRule

#page lemma const (C : ℝ)
  : lim ∞ (Const C) = the C
:= sorry

theorem_info const {
  -- name := "Constant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Constant"]
}

#page lemma ident
  : lim ∞ Ident = ∞
:= sorry

theorem_info ident {
  -- name := "Identity function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Identity"]
}

#page lemma abs
  : lim ∞ Abs = +∞
:= sorry

theorem_info abs {
  -- name := "Absolute value function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Abs"]
}

#page lemma sqrt
  : lim ∞ Sqrt = diverg
:= sorry

theorem_info sqrt {
  -- name := "Square root function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Sqrt"]
}

#page lemma power (a : {x : ℝ // x > 0})
  : lim ∞ (Power a) = diverg
:= sorry

theorem_info power {
  -- name := "Power function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Power"]
}

#page lemma exp
  : lim ∞ Exp = diverg
:= sorry

theorem_info exp {
  -- name := "Natural exponential function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Exp"]
}

#page lemma sin
  : lim ∞ Sin = diverg
:= sorry

theorem_info sin {
  -- name := "Sine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Sin"]
}

#page lemma cos
  : lim ∞ Cos = diverg
:= sorry

theorem_info cos {
  -- name := "Cosine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Cos"]
}

#page lemma tan
  : lim ∞ Tan = diverg
:= sorry

theorem_info tan {
  -- name := "Tangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Tan"]
}

#page lemma cot
  : lim ∞ Cot = diverg
:= sorry

theorem_info cot {
  -- name := "Cotangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Cot"]
}

#page lemma sec
  : lim ∞ Sec = diverg
:= sorry

theorem_info sec {
  -- name := "Secant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Sec"]
}

#page lemma csc
  : lim ∞ Csc = diverg
:= sorry

theorem_info csc {
  -- name := "Cosecant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Csc"]
}

#page lemma sinh
  : lim ∞ Sinh = ∞
:= sorry

theorem_info sinh {
  -- name := "Hyperbolic sine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Sinh"]
}

#page lemma cosh
  : lim ∞ Cosh = +∞
:= sorry

theorem_info cosh {
  -- name := "Hyperbolic cosine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Cosh"]
}

#page lemma tanh
  : lim ∞ Tanh = diverg
:= sorry

theorem_info tanh {
  -- name := "Hyperbolic tangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Tanh"]
}

#page lemma coth
  : lim ∞ Coth = diverg
:= sorry

theorem_info coth {
  -- name := "Hyperbolic cotangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Coth"]
}

#page lemma sech
  : lim ∞ Sech = the 0
:= sorry

theorem_info sech {
  -- name := "Hyperbolic secant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Sech"]
}

#page lemma csch
  : lim ∞ Csch = the 0
:= sorry

theorem_info csch {
  -- name := "Hyperbolic cosecant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Csch"]
}

#page lemma arcsin
  : lim ∞ Arcsin = diverg
:= sorry

theorem_info arcsin {
  -- name := "Arc-sine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arcsin"]
}

#page lemma arccos
  : lim ∞ Arccos = diverg
:= sorry

theorem_info arccos {
  -- name := "Arc-cosine function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arccos"]
}

#page lemma arctan
  : lim ∞ Arctan = diverg
:= sorry

theorem_info arctan {
  -- name := "Arc-tangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arctan"]
}

#page lemma arccot
  : lim ∞ Arccot = diverg
:= sorry

theorem_info arccot {
  -- name := "Arc-cotangent function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arccot"]
}

#page lemma arcsec
  : lim ∞ Arcsec = the (π / 2)
:= sorry

theorem_info arcsec {
  -- name := "Arc-secant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arcsec"]
}

#page lemma arccsc
  : lim ∞ Arccsc = the 0
:= sorry

theorem_info arccsc {
  -- name := "Arc-cosecant function's limit expression at infinity",
  -- tags := ["_ExprRule_", "InftyLimitExpr", "Arccsc"]
}

end InftyLimitExprRule
