/-
    «Calculus_21».Derivative.Tactics.Calc
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Elementary


namespace Calculus_21

section
variable (f : RFunction) (x₀ : ℝ) (cond : outParam Prop) (val : outParam ℝ')

class AutoDeriv where
  eq : cond → D f x₀ = val

class AutoLeftDeriv where
  eq : cond → D₋ f x₀ = val

class AutoRightDeriv where
  eq : cond → D₊ f x₀ = val

end

local macro "deriving_from" rule:tactic : term => do
  let value ← match rule with
  | `(tactic| deriv_smul) => `(term| (_ * _ : LimitValue))
  | `(tactic| deriv_add) => `(term| (_ + _ : LimitValue))
  | `(tactic| deriv_neg) => `(term| (- _ : LimitValue))
  | `(tactic| deriv_sub) => `(term| (_ - _ : LimitValue))
  | `(tactic| deriv_mul) => `(term| (_ + _: LimitValue))
  | `(tactic| deriv_inv) => `(term| (_ / _ : LimitValue))
  | `(tactic| deriv_div) => `(term| (_ / _ : LimitValue))
  | _ => Lean.Macro.throwErrorAt rule "unexpected tactic"
  let convert ← match rule with
  | `(tactic| deriv_smul)
  | `(tactic| deriv_add)
  | `(tactic| deriv_neg)
  | `(tactic| deriv_sub) => `(tactic| intro_proper)
  | _ => `(tactic| skip)
  `(term| by
    constructor; intro _; change_to =?
    try casesm * _ ∧ _
    calc
      _ =? $value := by
        $convert:tactic
        $rule:tactic
      _ = the _ := by
        try casesm * _ ∧ _
        try rw [DerivExprRule.const]
        try rw [LeftDerivExprRule.const]
        try rw [RightDerivExprRule.const]
        try rw [DerivExprRule.ident]
        try rw [LeftDerivExprRule.ident]
        try rw [RightDerivExprRule.ident]
        repeat rw [AutoDeriv.eq]
        repeat rw [AutoLeftDeriv.eq]
        repeat rw [AutoRightDeriv.eq]
        repeat rw [AutoLeftLimit.eq]
        repeat rw [AutoRightLimit.eq]
        expr_simp; all_goals first | trivial | ring_nf
  )

section
variable {f g : RFunction} {x₀ D₁ D₂ : ℝ} {c₁ c₂ : Prop}

instance deriv_smul {k : ℝ} [AutoDeriv f x₀ c₁ D₁]
  : AutoDeriv (fun x ↦ k * f x) x₀ c₁ (k * D₁)
:= sorry -- deriving_from deriv_smul

instance deriv_add [AutoDeriv f x₀ c₁ D₁] [AutoDeriv g x₀ c₂ D₂]
  : AutoDeriv (fun x ↦ f x + g x) x₀ (c₁ ∧ c₂) (D₁ + D₂)
:= sorry -- deriving_from deriv_add

instance deriv_neg [AutoDeriv f x₀ c₁ D₁]
  : AutoDeriv (fun x ↦ - f x) x₀ c₁ (-D₁)
:= sorry -- deriving_from deriv_neg

instance deriv_sub [AutoDeriv f x₀ c₁ D₁] [AutoDeriv g x₀ c₂ D₂]
  : AutoDeriv (fun x ↦ f x - g x) x₀ (c₁ ∧ c₂) (D₁ - D₂)
:= sorry -- deriving_from deriv_sub

instance deriv_mul [AutoDeriv f x₀ c₁ D₁] [AutoDeriv g x₀ c₂ D₂]
  : AutoDeriv (fun x ↦ f x * g x) x₀ (c₁ ∧ c₂) (D₁ * g x₀ + D₂ * f x₀)
:= sorry -- deriving_from deriv_mul

instance deriv_inv [AutoDeriv f x₀ c₁ D₁]
  : AutoDeriv (fun x ↦ (f x)⁻¹) x₀ (c₁ ∧ f x₀ ≠ 0) (-D₁ / f x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_inv

instance deriv_div [AutoDeriv f x₀ c₁ D₁] [AutoDeriv g x₀ c₂ D₂]
  : AutoDeriv (fun x ↦ f x / g x) x₀ (c₁ ∧ c₂ ∧ g x₀ ≠ 0) ((D₁ * g x₀ - D₂ * f x₀) / g x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_div

instance deriv_const {C : ℝ}
  : AutoDeriv (Const C) x₀ True 0
:= sorry -- deriving_from DerivExprRule.const

instance deriv_ident
  : AutoDeriv Ident x₀ True 1
:= sorry -- deriving_from DerivExprRule.ident

instance deriv_abs
  : AutoDeriv Abs x₀ (x₀ ≠ 0) (x₀ / |x₀|)
:= sorry -- deriving_from DerivExprRule.abs

instance deriv_sqrt
  : AutoDeriv Sqrt x₀ (x₀ > 0) (2 * √x₀)⁻¹
:= sorry -- deriving_from DerivExprRule.sqrt

instance deriv_power {a : ℝ}
  : AutoDeriv (Power a) x₀ (x₀ > 0) (a * x₀ ^ (a - 1 : ℝ'))
:= sorry -- deriving_from DerivExprRule.power

instance deriv_exp
  : AutoDeriv Exp x₀ True (exp1 ^ (x₀ : ℝ'))
:= sorry -- deriving_from DerivExprRule.exp

instance deriv_expb {a : ℝ}
  : AutoDeriv (Expb a) x₀ (a > 0) (Real.log a * a ^ (x₀ : ℝ'))
:= sorry -- deriving_from DerivExprRule.expb

instance deriv_log
  : AutoDeriv Log x₀ (x₀ > 0) x₀⁻¹
:= sorry -- deriving_from DerivExprRule.log

instance deriv_logb {a : ℝ}
  : AutoDeriv (Logb a) x₀ (x₀ > 0 ∧ a > 0 ∧ a ≠ 1) (Real.log a * x₀)⁻¹
:= sorry -- deriving_from DerivExprRule.logb

instance deriv_sin
  : AutoDeriv Sin x₀ True (Real.cos x₀)
:= sorry -- deriving_from DerivExprRule.sin

instance deriv_cos
  : AutoDeriv Cos x₀ True (- Real.sin x₀)
:= sorry -- deriving_from DerivExprRule.cos

instance deriv_tan
  : AutoDeriv Tan x₀ (Real'.cos_ne0 x₀) (Real.sec x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from DerivExprRule.tan

instance deriv_cot
  : AutoDeriv Cot x₀ (Real'.sin_ne0 x₀) (- Real.csc x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from DerivExprRule.cot

instance deriv_sec
  : AutoDeriv Sec x₀ (Real'.cos_ne0 x₀) (Real.tan x₀ * Real.sec x₀)
:= sorry -- deriving_from DerivExprRule.sec

instance deriv_csc
  : AutoDeriv Csc x₀ (Real'.sin_ne0 x₀) (- Real.cot x₀ * Real.csc x₀)
:= sorry -- deriving_from DerivExprRule.csc

instance deriv_sinh
  : AutoDeriv Sinh x₀ True (Real.cosh x₀)
:= sorry -- deriving_from DerivExprRule.sinh

instance deriv_cosh
  : AutoDeriv Cosh x₀ True (Real.sinh x₀)
:= sorry -- deriving_from DerivExprRule.cosh

instance deriv_tanh
  : AutoDeriv Tanh x₀ True (Real.sech x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from DerivExprRule.tanh

instance deriv_coth
  : AutoDeriv Coth x₀ (x₀ ≠ 0) (- Real.csch x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from DerivExprRule.coth

instance deriv_sech
  : AutoDeriv Sech x₀ True (- Real.tanh x₀ * Real.sech x₀)
:= sorry -- deriving_from DerivExprRule.sech

instance deriv_csch
  : AutoDeriv Csch x₀ (x₀ ≠ 0) (- Real.coth x₀ * Real.csch x₀)
:= sorry -- deriving_from DerivExprRule.csch

instance deriv_arcsin
  : AutoDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1) (1 / √(1 - x₀ ^ 2))
:= sorry -- deriving_from DerivExprRule.arcsin

instance deriv_arccos
  : AutoDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1) (-1 / √(1 - x₀ ^ 2))
:= sorry -- deriving_from DerivExprRule.arccos

instance deriv_arctan
  : AutoDeriv Arctan x₀ True (1 + x₀ ^ ↑ₙ 2)⁻¹
:= sorry -- deriving_from DerivExprRule.arctan

instance deriv_arccot
  : AutoDeriv Arccot x₀ True (-1 / (1 + x₀ ^ ↑ₙ 2))
:= sorry -- deriving_from DerivExprRule.arccot

instance deriv_arcsec
  : AutoDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1) (1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from DerivExprRule.arcsec

instance deriv_arccsc
  : AutoDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1) (-1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from DerivExprRule.arccsc

instance leftderiv_smul [AutoLeftDeriv f x₀ c₁ D₁]
  : AutoLeftDeriv (fun x ↦ k * f x) x₀ c₁ (k * D₁)
:= sorry -- deriving_from deriv_smul

instance leftderiv_add [AutoLeftDeriv f x₀ c₁ D₁] [AutoLeftDeriv g x₀ c₂ D₂]
  : AutoLeftDeriv (fun x ↦ f x + g x) x₀ (c₁ ∧ c₂) (D₁ + D₂)
:= sorry -- deriving_from deriv_add

instance leftderiv_neg [AutoLeftDeriv f x₀ c₁ D₁]
  : AutoLeftDeriv (fun x ↦ - f x) x₀ c₁ (-D₁)
:= sorry -- deriving_from deriv_neg

instance leftderiv_sub [AutoLeftDeriv f x₀ c₁ D₁] [AutoLeftDeriv g x₀ c₂ D₂]
  : AutoLeftDeriv (fun x ↦ f x - g x) x₀ (c₁ ∧ c₂) (D₁ - D₂)
:= sorry -- deriving_from deriv_sub

instance leftderiv_mul [AutoLeftDeriv f x₀ c₁ D₁] [AutoLeftDeriv g x₀ c₂ D₂]
  : AutoLeftDeriv (fun x ↦ f x * g x) x₀ (c₁ ∧ c₂) (D₁ * g x₀ + D₂ * f x₀)
:= sorry -- deriving_from deriv_mul

instance leftderiv_inv [AutoLeftDeriv f x₀ c₁ D₁]
  : AutoLeftDeriv (fun x ↦ (f x)⁻¹) x₀ (c₁ ∧ f x₀ ≠ 0) (-D₁ / f x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_inv

instance leftderiv_div [AutoLeftDeriv f x₀ c₁ D₁] [AutoLeftDeriv g x₀ c₂ D₂]
  : AutoLeftDeriv (fun x ↦ f x / g x) x₀ (c₁ ∧ c₂ ∧ g x₀ ≠ 0) ((D₁ * g x₀ - D₂ * f x₀) / g x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_div

instance leftderiv_const {C : ℝ}
  : AutoLeftDeriv (Const C) x₀ True 0
:= sorry -- deriving_from LeftDerivExprRule.const

instance leftderiv_ident
  : AutoLeftDeriv Ident x₀ True 1
:= sorry -- deriving_from LeftDerivExprRule.ident

instance leftderiv_abs
  : AutoLeftDeriv Abs x₀ (x₀ ≠ 0) (x₀ / |x₀|)
:= sorry -- deriving_from LeftDerivExprRule.abs

instance leftderiv_sqrt
  : AutoLeftDeriv Sqrt x₀ (x₀ > 0) (2 * √x₀)⁻¹
:= sorry -- deriving_from LeftDerivExprRule.sqrt

instance leftderiv_power {a : ℝ}
  : AutoLeftDeriv (Power a) x₀ (x₀ > 0) (a * x₀ ^ (a - 1 : ℝ'))
:= sorry -- deriving_from LeftDerivExprRule.power

instance leftderiv_exp
  : AutoLeftDeriv Exp x₀ True (↑exp1 ^ (x₀ : ℝ'))
:= sorry -- deriving_from LeftDerivExprRule.exp

instance leftderiv_expb {a : ℝ}
  : AutoLeftDeriv (Expb a) x₀ (a > 0) (Real.log a * a ^ (x₀ : ℝ'))
:= sorry -- deriving_from LeftDerivExprRule.expb

instance leftderiv_log
  : AutoLeftDeriv Log x₀ (x₀ > 0) x₀⁻¹
:= sorry -- deriving_from LeftDerivExprRule.log

instance leftderiv_logb {a : ℝ}
  : AutoLeftDeriv (Logb a) x₀ (x₀ > 0 ∧ a > 0 ∧ a ≠ 1) (Real.log a * x₀)⁻¹
:= sorry -- deriving_from LeftDerivExprRule.logb

instance leftderiv_sin
  : AutoLeftDeriv Sin x₀ True (Real.cos x₀)
:= sorry -- deriving_from LeftDerivExprRule.sin

instance leftderiv_cos
  : AutoLeftDeriv Cos x₀ True (- Real.sin x₀)
:= sorry -- deriving_from LeftDerivExprRule.cos

instance leftderiv_tan
  : AutoLeftDeriv Tan x₀ (Real'.cos_ne0 x₀) (Real.sec x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from LeftDerivExprRule.tan

instance leftderiv_cot
  : AutoLeftDeriv Cot x₀ (Real'.sin_ne0 x₀) (- Real.csc x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from LeftDerivExprRule.cot

instance leftderiv_sec
  : AutoLeftDeriv Sec x₀ (Real'.cos_ne0 x₀) (Real.tan x₀ * Real.sec x₀)
:= sorry -- deriving_from LeftDerivExprRule.sec

instance leftderiv_csc
  : AutoLeftDeriv Csc x₀ (Real'.sin_ne0 x₀) (- Real.cot x₀ * Real.csc x₀)
:= sorry -- deriving_from LeftDerivExprRule.csc

instance leftderiv_sinh
  : AutoLeftDeriv Sinh x₀ True (Real.cosh x₀)
:= sorry -- deriving_from LeftDerivExprRule.sinh

instance leftderiv_cosh
  : AutoLeftDeriv Cosh x₀ True (Real.sinh x₀)
:= sorry -- deriving_from LeftDerivExprRule.cosh

instance leftderiv_tanh
  : AutoLeftDeriv Tanh x₀ True (Real.sech x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from LeftDerivExprRule.tanh

instance leftderiv_coth
  : AutoLeftDeriv Coth x₀ (x₀ ≠ 0) (- Real.csch x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from LeftDerivExprRule.coth

instance leftderiv_sech
  : AutoLeftDeriv Sech x₀ True (- Real.tanh x₀ * Real.sech x₀)
:= sorry -- deriving_from LeftDerivExprRule.sech

instance leftderiv_csch
  : AutoLeftDeriv Csch x₀ (x₀ ≠ 0) (- Real.coth x₀ * Real.csch x₀)
:= sorry -- deriving_from LeftDerivExprRule.csch

instance leftderiv_arcsin
  : AutoLeftDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1) (1 / √(1 - x₀ ^ 2))
:= sorry -- deriving_from LeftDerivExprRule.arcsin

instance leftderiv_arccos
  : AutoLeftDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1) (-1 / √(1 - x₀ ^ 2))
:= sorry -- deriving_from LeftDerivExprRule.arccos

instance leftderiv_arctan
  : AutoLeftDeriv Arctan x₀ True (1 + x₀ ^ ↑ₙ 2)⁻¹
:= sorry -- deriving_from LeftDerivExprRule.arctan

instance leftderiv_arccot
  : AutoLeftDeriv Arccot x₀ True (-1 / (1 + x₀ ^ ↑ₙ 2))
:= sorry -- deriving_from LeftDerivExprRule.arccot

instance leftderiv_arcsec
  : AutoLeftDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1) (1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from LeftDerivExprRule.arcsec

instance leftderiv_arccsc
  : AutoLeftDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1) (-1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from LeftDerivExprRule.arccsc

instance rightderiv_smul [AutoRightDeriv f x₀ c₁ D₁]
  : AutoRightDeriv (fun x ↦ k * f x) x₀ c₁ (k * D₁)
:= sorry -- deriving_from deriv_smul

instance rightderiv_add [AutoRightDeriv f x₀ c₁ D₁] [AutoRightDeriv g x₀ c₂ D₂]
  : AutoRightDeriv (fun x ↦ f x + g x) x₀ (c₁ ∧ c₂) (D₁ + D₂)
:= sorry -- deriving_from deriv_add

instance rightderiv_neg [AutoRightDeriv f x₀ c₁ D₁]
  : AutoRightDeriv (fun x ↦ - f x) x₀ c₁ (-D₁)
:= sorry -- deriving_from deriv_neg

instance rightderiv_sub [AutoRightDeriv f x₀ c₁ D₁] [AutoRightDeriv g x₀ c₂ D₂]
  : AutoRightDeriv (fun x ↦ f x - g x) x₀ (c₁ ∧ c₂) (D₁ - D₂)
:= sorry -- deriving_from deriv_sub

instance rightderiv_mul [AutoRightDeriv f x₀ c₁ D₁] [AutoRightDeriv g x₀ c₂ D₂]
  : AutoRightDeriv (fun x ↦ f x * g x) x₀ (c₁ ∧ c₂) (D₁ * g x₀ + D₂ * f x₀)
:= sorry -- deriving_from deriv_mul

instance rightderiv_inv [AutoRightDeriv f x₀ c₁ D₁]
  : AutoRightDeriv (fun x ↦ (f x)⁻¹) x₀ (c₁ ∧ f x₀ ≠ 0) (-D₁ / f x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_inv

instance rightderiv_div [AutoRightDeriv f x₀ c₁ D₁] [AutoRightDeriv g x₀ c₂ D₂]
  : AutoRightDeriv (fun x ↦ f x / g x) x₀ (c₁ ∧ c₂ ∧ g x₀ ≠ 0)
    ((D₁ * g x₀ - D₂ * f x₀) / g x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from deriv_div

instance rightderiv_const {C : ℝ}
  : AutoRightDeriv (Const C) x₀ True 0
:= sorry -- deriving_from RightDerivExprRule.const

instance rightderiv_ident
  : AutoRightDeriv Ident x₀ True 1
:= sorry -- deriving_from RightDerivExprRule.ident

instance rightderiv_abs
  : AutoRightDeriv Abs x₀ (x₀ ≠ 0) (x₀ / |x₀|)
:= sorry -- deriving_from RightDerivExprRule.abs

instance rightderiv_sqrt
  : AutoRightDeriv Sqrt x₀ (x₀ > 0) (2 * Real'.sqrt x₀)⁻¹
:= sorry -- deriving_from RightDerivExprRule.sqrt

instance rightderiv_power {a : ℝ}
  : AutoRightDeriv (Power a) x₀ (x₀ > 0 ∨ (a ≥ 1 ∧ x₀ = 0)) (a * x₀ ^ (a - 1 : ℝ'))
:= sorry -- deriving_from RightDerivExprRule.power

instance rightderiv_exp
  : AutoRightDeriv Exp x₀ True (↑exp1 ^ (x₀ : ℝ'))
:= sorry -- deriving_from RightDerivExprRule.exp

instance rightderiv_expb {a : ℝ}
  : AutoRightDeriv (Expb a) x₀ (a > 0) (Real.log a * a ^ (x₀ : ℝ'))
:= sorry -- deriving_from RightDerivExprRule.expb

instance rightderiv_log
  : AutoRightDeriv Log x₀ (x₀ > 0) x₀⁻¹
:= sorry -- deriving_from RightDerivExprRule.log

instance rightderiv_logb {a : ℝ}
  : AutoRightDeriv (Logb a) x₀ (x₀ > 0 ∧ a > 0 ∧ a ≠ 1) (Real.log a * x₀)⁻¹
:= sorry -- deriving_from RightDerivExprRule.logb

instance rightderiv_sin
  : AutoRightDeriv Sin x₀ True (Real.cos x₀)
:= sorry -- deriving_from RightDerivExprRule.sin

instance rightderiv_cos
  : AutoRightDeriv Cos x₀ True (- Real.sin x₀)
:= sorry -- deriving_from RightDerivExprRule.cos

instance rightderiv_tan
  : AutoRightDeriv Tan x₀ (Real'.cos_ne0 x₀) (Real.sec x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from RightDerivExprRule.tan

instance rightderiv_cot
  : AutoRightDeriv Cot x₀ (Real'.sin_ne0 x₀) (- Real.csc x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from RightDerivExprRule.cot

instance rightderiv_sec
  : AutoRightDeriv Sec x₀ (Real'.cos_ne0 x₀) (Real.tan x₀ * Real.sec x₀)
:= sorry -- deriving_from RightDerivExprRule.sec

instance rightderiv_csc
  : AutoRightDeriv Csc x₀ (Real'.sin_ne0 x₀) (- Real.cot x₀ * Real.csc x₀)
:= sorry -- deriving_from RightDerivExprRule.csc

instance rightderiv_sinh
  : AutoRightDeriv Sinh x₀ True (Real.cosh x₀)
:= sorry -- deriving_from RightDerivExprRule.sinh

instance rightderiv_cosh
  : AutoRightDeriv Cosh x₀ True (Real.sinh x₀)
:= sorry -- deriving_from RightDerivExprRule.cosh

instance rightderiv_tanh
  : AutoRightDeriv Tanh x₀ True (Real.sech x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from RightDerivExprRule.tanh

instance rightderiv_coth
  : AutoRightDeriv Coth x₀ (x₀ ≠ 0) (- Real.csch x₀ ^ ↑ₙ 2)
:= sorry -- deriving_from RightDerivExprRule.coth

instance rightderiv_sech
  : AutoRightDeriv Sech x₀ True (- Real.tanh x₀ * Real.sech x₀)
:= sorry -- deriving_from RightDerivExprRule.sech

instance rightderiv_csch
  : AutoRightDeriv Csch x₀ (x₀ ≠ 0) (- Real.coth x₀ * Real.csch x₀)
:= sorry -- deriving_from RightDerivExprRule.csch

instance rightderiv_arcsin
  : AutoRightDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1) (1 / Real'.sqrt (1 - x₀ ^ ↑ₙ 2))
:= sorry -- deriving_from RightDerivExprRule.arcsin

instance rightderiv_arccos
  : AutoRightDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1) (-1 / Real'.sqrt (1 - x₀ ^ ↑ₙ 2))
:= sorry -- deriving_from RightDerivExprRule.arccos

instance rightderiv_arctan
  : AutoRightDeriv Arctan x₀ True (1 + x₀ ^ ↑ₙ 2)⁻¹
:= sorry -- deriving_from RightDerivExprRule.arctan

instance rightderiv_arccot
  : AutoRightDeriv Arccot x₀ True (-1 / (1 + x₀ ^ ↑ₙ 2))
:= sorry -- deriving_from RightDerivExprRule.arccot

instance rightderiv_arcsec
  : AutoRightDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1) (1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from RightDerivExprRule.arcsec

instance rightderiv_arccsc
  : AutoRightDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1) (-1 / (|x₀| * Real'.sqrt (x₀ ^ ↑ₙ 2 - 1)))
:= sorry -- deriving_from RightDerivExprRule.arccsc

end

section
variable {x₀ : ℝ} {f : RFunction} {cond : Prop} {val : ℝ'}

lemma autoDeriv [AutoDeriv f x₀ cond val]
  : cond → D f x₀ = val
:= AutoDeriv.eq

lemma autoLeftDeriv [AutoLeftDeriv f x₀ cond val]
  : cond → D₋ f x₀ = val
:= AutoLeftDeriv.eq

lemma autoRightDeriv [AutoRightDeriv f x₀ cond val]
  : cond → D₊ f x₀ = val
:= AutoRightDeriv.eq

end


/-- **Derivative Calculator**

    __Usage__ `deriv_calc`

    - Rewrites supported finite derivatives at real points in the goal, including
      - `DerivExpr` (`D f x`)
      - `LeftDerivExpr` (`D₋ f x`)
      - `RightDerivExpr` (`D₊ f x`)

    - `deriv_calc` uses the registered `AutoDeriv`, `AutoLeftDeriv` and
      `AutoRightDeriv` instances for arithmetic operations, elementary functions
      and their compositions, then attempts to simplify and solve remaining goals.

    - Side conditions from the instances are combined by conjunction. The
      following are sufficient conditions used by the current instances. Unless a
      direction is specified, they apply to `D`, `D₋` and `D₊`:

      - `f x ≠ 0` for `D f⁻¹ x`
      - `g x ≠ 0` for `D (f / g) x`
      - `x ≠ 0` for `D abs x`
      - `x > 0` for `D sqrt x`
      - `x > 0` for `D (Power a) x` and `D₋ (Power a) x`
      - `x > 0 ∨ (a ≥ 1 ∧ x = 0)` for `D₊ (Power a) x`
      - `n > 0 ∨ x ≠ 0` for `D (npow n) x`, where `n : ℤ` or `n : ℕ`
      - `a > 0` for `D (Expb a) x`
      - `x > 0` for `D ln x`
      - `x > 0 ∧ a > 0 ∧ a ≠ 1` for `D (log a) x`
      - `cos x ≠ 0` for `D tan x`
      - `sin x ≠ 0` for `D cot x`
      - `cos x ≠ 0` for `D sec x`
      - `sin x ≠ 0` for `D csc x`
      - `x ≠ 0` for `D coth x`
      - `x ≠ 0` for `D csch x`
      - `x > -1 ∧ x < 1` for `D arcsin x`
      - `x > -1 ∧ x < 1` for `D arccos x`
      - `x < -1 ∨ x > 1` for `D arcsec x`
      - `x < -1 ∨ x > 1` for `D arccsc x`

      For a composite `h ∘ f`, retain the conditions for the inner derivative and
      apply the outer function's conditions at the value `f x`. The composition
      instances use a two-sided derivative of the outer function, even when the
      inner derivative is one-sided. In particular, composing with `pow a`
      requires `f x > 0` in all three directions; the zero-endpoint case listed
      for the direct right derivative does not extend to arbitrary composites.

    - Side conditions can be supplied as hypotheses. `auto_side_condition` also
      attempts to discharge them using:
      - `trivial`
      - `tauto`
      - `positivity`
      - `norm_num`
      - `nlinarith`

      After rewriting, `expr_simp` and `auto_solver` attempt further
      simplification and goal closure, including `field_simp` and `grind`.

    __Examples__
    ```lean
    variable {a x : ℝ}
    example (_ : cos x ≠ 0)
      : D tan x + D sec x = the (sec x * (sec x + tan x))
    := by deriv_calc
    example (_ : x > 0) (_ : ln x > 0)
      : D (fun x ↦ ln (ln x)) x = the (1 / (x * ln x))
    := by deriv_calc
    example (_ : x ≠ 0)
      : D (fun x ↦ √(|x| + 1)) x = the (x / (2 * |x| * √(|x| + 1)))
    := by deriv_calc
    example
      : D₋ sin x + D₊ cos x = the (cos x - sin x)
    := by deriv_calc
    example (_ : a ≥ 1)
      : D₊ (Power a) 0 = the (a * (0 : ℝ) ^ (a - 1))
    := by deriv_calc
    ```
-/
macro "deriv_calc" : tactic => `(tactic| focus
  intros
  try elementary_simp
  simp (discharger := auto_side_condition) only
    [autoDeriv, autoLeftDeriv, autoRightDeriv]
  try expr_simp
  try auto_solver
)

script_macro «deriv_calc» "deriv_calc" => `(tactic| deriv_calc)
script_info «deriv_calc» {
  template := [{
    lang := "zh", tag := "计算",
    content := ""
  }, {
    lang := "en", tag := "calc",
    content := ""
  }]
}


section
variable {a x : ℝ}

/-
example (_ : cos x ≠ 0)
  : D tan x + D sec x = the (sec x * (sec x + tan x))
:= by deriv_calc
example (_ : x > 0) (_ : ln x > 0)
  : D (fun x ↦ ln (ln x)) x = the (1 / (x * ln x))
:= by deriv_calc
example (_ : x ≠ 0)
  : D (fun x ↦ √(|x| + 1)) x = the (x / (2 * |x| * √(|x| + 1)))
:= by deriv_calc
example
  : D₋ sin x + D₊ cos x = the (cos x - sin x)
:= by deriv_calc
example (_ : a ≥ 1)
  : D₊ (Power a) 0 = the (a * (0 : ℝ) ^ (a - 1))
:= by deriv_calc
-/

end
