/-
    «Calculus_21».Limit.Tactics.Cont
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Rules
import «Calculus_21».Limit.Expr.Elementary


namespace Calculus_21

section
variable (f : RFunction) (x₀ : ℝ) (cond : outParam Prop) (val : outParam ℝ)

class AutoFuncLimit where
  eq : cond → lim x₀ f = the val

class AutoLeftLimit where
  eq : cond → lim₋ x₀ f = the val

class AutoRightLimit where
  eq : cond → lim₊ x₀ f = the val

end

local macro "deriving_from" rule:tactic : term => do
  let value ← match rule with
  | `(tactic| lim_smul) => `(term| (_ * _ : LimitValue))
  | `(tactic| lim_add) => `(term| (_ + _ : LimitValue))
  | `(tactic| lim_neg) => `(term| (- _ : LimitValue))
  | `(tactic| lim_sub) => `(term| (_ - _ : LimitValue))
  | `(tactic| lim_mul) => `(term| (_ * _ : LimitValue))
  | `(tactic| lim_inv) => `(term| (_⁻¹ : LimitValue))
  | `(tactic| lim_div) => `(term| (_ / _ : LimitValue))
  | _ => Lean.Macro.throwErrorAt rule "unexpected tactic"
  `(term| by
    constructor; intro h; change_to =.
    calc
      _ =. $value := by $rule:tactic
      _ = the _ := by
        try cases_type* And Exists
        repeat rw [AutoFuncLimit.eq]
        repeat rw [AutoLeftLimit.eq]
        repeat rw [AutoRightLimit.eq]
        expr_simp; all_goals trivial
  )

section
variable {f g : RFunction} {x₀ L₁ L₂ : ℝ} {c₁ c₂ : Prop}

instance funclimit_smul {k : ℝ} [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ k * f x) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance funclimit_add [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x + g x) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance funclimit_neg [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ - f x) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance funclimit_sub [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x - g x) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance funclimit_mul [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x * g x) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance funclimit_inv [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ (f x)⁻¹) x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance funclimit_div [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x / g x) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
-- The outer limit must equal its value at the inner limit point.
instance funclimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoFuncLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoFuncLimit (fun x ↦ f (g x)) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= sorry
-/

instance funclimit_const {C : ℝ}
  : AutoFuncLimit (Const C) x₀ True C
:= ⟨fun _ => FuncLimitExprRule.const C⟩

instance funclimit_ident
  : AutoFuncLimit Ident x₀ True x₀
:= ⟨fun _ => FuncLimitExprRule.ident⟩

instance funclimit_abs
  : AutoFuncLimit Abs x₀ True |x₀|
:= ⟨fun _ => FuncLimitExprRule.abs⟩

instance funclimit_sqrt
  : AutoFuncLimit Sqrt x₀ (x₀ > 0) √x₀
:= ⟨FuncLimitExprRule.sqrt⟩

instance funclimit_power {a : ℝ}
  : AutoFuncLimit (Power a) x₀ (a > 0 ∧ x₀ > 0) (x₀ ^ a)
:= ⟨fun h => FuncLimitExprRule.power a h.1 h.2⟩

instance funclimit_exp
  : AutoFuncLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => FuncLimitExprRule.exp⟩

instance funclimit_ewpb {a : ℝ}
  : AutoFuncLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => FuncLimitExprRule.expb a h⟩

instance funclimit_log
  : AutoFuncLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨FuncLimitExprRule.log⟩

instance funclimit_logb {a : ℝ}
  : AutoFuncLimit (Logb a) x₀ (a > 0 ∧ a ≠ 1 ∧ x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => FuncLimitExprRule.logb a ⟨h.1, h.2.1⟩ h.2.2⟩

instance funclimit_sin
  : AutoFuncLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => FuncLimitExprRule.sin⟩

instance funclimit_cos
  : AutoFuncLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => FuncLimitExprRule.cos⟩

instance funclimit_tan
  : AutoFuncLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨FuncLimitExprRule.tan⟩

instance funclimit_cot
  : AutoFuncLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨FuncLimitExprRule.cot⟩

instance funclimit_sec
  : AutoFuncLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨FuncLimitExprRule.sec⟩

instance funclimit_csc
  : AutoFuncLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨FuncLimitExprRule.csc⟩

instance funclimit_sinh
  : AutoFuncLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => FuncLimitExprRule.sinh⟩

instance funclimit_cosh
  : AutoFuncLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => FuncLimitExprRule.cosh⟩

instance funclimit_tanh
  : AutoFuncLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => FuncLimitExprRule.tanh⟩

instance funclimit_coth
  : AutoFuncLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨FuncLimitExprRule.coth⟩

instance funclimit_sech
  : AutoFuncLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => FuncLimitExprRule.sech⟩

instance funclimit_csch
  : AutoFuncLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨FuncLimitExprRule.csch⟩

instance funclimit_arcsin
  : AutoFuncLimit Arcsin x₀ (x₀ > -1 ∧ x₀ < 1) (Real.arcsin x₀)
:= ⟨FuncLimitExprRule.arcsin⟩

instance funclimit_arccos
  : AutoFuncLimit Arccos x₀ (x₀ > -1 ∧ x₀ < 1) (Real.arccos x₀)
:= ⟨FuncLimitExprRule.arccos⟩

instance funclimit_arctan
  : AutoFuncLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => FuncLimitExprRule.arctan⟩

instance funclimit_arccot
  : AutoFuncLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => FuncLimitExprRule.arccot⟩

instance funclimit_arcsec
  : AutoFuncLimit Arcsec x₀ (x₀ < -1 ∨ x₀ > 1) (Real.arcsec x₀)
:= ⟨FuncLimitExprRule.arcsec⟩

instance funclimit_arccsc
  : AutoFuncLimit Arccsc x₀ (x₀ < -1 ∨ x₀ > 1) (Real.arccsc x₀)
:= ⟨FuncLimitExprRule.arccsc⟩

instance leftlimit_smul {k : ℝ} [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit ((k : ℝ') • f) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance leftlimit_add [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f + g) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance leftlimit_neg [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit (-f) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance leftlimit_sub [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f - g) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance leftlimit_mul [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f * g) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance leftlimit_inv [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit f⁻¹ x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance leftlimit_div [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f / g) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
instance leftlimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoLeftLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoLeftLimit (f ∘ᵈ g) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= by
  constructor
  rintro ⟨h, h_dom, h_f, h_eq⟩
  rw [h_eq]
  exact LeftLimit.toExpr <| LeftLimit.CompSV f g
    (LeftLimit.fromExpr (AutoLeftLimit.eq (f := g) (x₀ := x₀) h))
    (by
      simpa only [RFunction.isContinuousAt, h_eq] using
        FuncLimit.fromExpr ((inst_f h).eq h_f))
-/

instance leftlimit_const {C : ℝ}
  : AutoLeftLimit (Const C) x₀ True C
:= ⟨fun _ => LeftLimitExprRule.const C⟩

instance leftlimit_ident
  : AutoLeftLimit Ident x₀ True x₀
:= ⟨fun _ => LeftLimitExprRule.ident⟩

instance leftlimit_abs
  : AutoLeftLimit Abs x₀ True |x₀|
:= ⟨fun _ => LeftLimitExprRule.abs⟩

instance leftlimit_sqrt
  : AutoLeftLimit Sqrt x₀ (x₀ > 0) √x₀
:= ⟨LeftLimitExprRule.sqrt⟩

instance leftlimit_power {a : ℝ}
  : AutoLeftLimit (Power a) x₀ (a > 0 ∧ x₀ > 0) (x₀ ^ a)
:= ⟨fun h => LeftLimitExprRule.power a h.1 h.2⟩

instance leftlimit_exp
  : AutoLeftLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => LeftLimitExprRule.exp⟩

instance leftlimit_expb {a : ℝ}
  : AutoLeftLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => LeftLimitExprRule.expb a h⟩

instance leftlimit_log
  : AutoLeftLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨LeftLimitExprRule.ln⟩

instance leftlimit_logb {a : ℝ}
  : AutoLeftLimit (Logb a) x₀ (a > 0 ∧ a ≠ 1 ∧ x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => LeftLimitExprRule.log
    (⟨a, And.intro h.1 h.2.1⟩ : {x : ℝ // x > 0 ∧ x ≠ 1}) h.2.2⟩

instance leftlimit_sin
  : AutoLeftLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => LeftLimitExprRule.sin⟩

instance leftlimit_cos
  : AutoLeftLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => LeftLimitExprRule.cos⟩

instance leftlimit_tan
  : AutoLeftLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨LeftLimitExprRule.tan⟩

instance leftlimit_cot
  : AutoLeftLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨LeftLimitExprRule.cot⟩

instance leftlimit_sec
  : AutoLeftLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨LeftLimitExprRule.sec⟩

instance leftlimit_csc
  : AutoLeftLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨LeftLimitExprRule.csc⟩

instance leftlimit_sinh
  : AutoLeftLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => LeftLimitExprRule.sinh⟩

instance leftlimit_cosh
  : AutoLeftLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => LeftLimitExprRule.cosh⟩

instance leftlimit_tanh
  : AutoLeftLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => LeftLimitExprRule.tanh⟩

instance leftlimit_coth
  : AutoLeftLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨LeftLimitExprRule.coth⟩

instance leftlimit_sech
  : AutoLeftLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => LeftLimitExprRule.sech⟩

instance leftlimit_csch
  : AutoLeftLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨LeftLimitExprRule.csch⟩

instance leftlimit_arcsin
  : AutoLeftLimit Arcsin x₀ (x₀ > -1 ∧ x₀ ≤ 1) (Real.arcsin x₀)
:= ⟨LeftLimitExprRule.arcsin⟩

instance leftlimit_arccos
  : AutoLeftLimit Arccos x₀ (x₀ > -1 ∧ x₀ ≤ 1) (Real.arccos x₀)
:= ⟨LeftLimitExprRule.arccos⟩

instance leftlimit_arctan
  : AutoLeftLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => LeftLimitExprRule.arctan⟩

instance leftlimit_arccot
  : AutoLeftLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => LeftLimitExprRule.arccot⟩

instance leftlimit_arcsec
  : AutoLeftLimit Arcsec x₀ (x₀ ≤ -1 ∨ x₀ > 1) (Real.arcsec x₀)
:= ⟨LeftLimitExprRule.arcsec⟩

instance leftlimit_arccsc
  : AutoLeftLimit Arccsc x₀ (x₀ ≤ -1 ∨ x₀ > 1) (Real.arccsc x₀)
:= ⟨LeftLimitExprRule.arccsc⟩

instance rightlimit_smul {k : ℝ} [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit ((k : ℝ') • f) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance rightlimit_add [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f + g) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance rightlimit_neg [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit (-f) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance rightlimit_sub [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f - g) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance rightlimit_mul [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f * g) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance rightlimit_inv [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit f⁻¹ x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance rightlimit_div [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f / g) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
instance rightlimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoRightLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoRightLimit (f ∘ᵈ g) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= by
  constructor
  rintro ⟨h, h_dom, h_f, h_eq⟩
  rw [h_eq]
  exact RightLimit.toExpr <| RightLimit.CompSV f g
    (RightLimit.fromExpr (AutoRightLimit.eq (f := g) (x₀ := x₀) h))
    (by
      simpa only [RFunction.isContinuousAt, h_eq] using
        FuncLimit.fromExpr ((inst_f h).eq h_f))
-/

instance rightlimit_const {C : ℝ}
  : AutoRightLimit (Const C) x₀ True C
:= ⟨fun _ => RightLimitExprRule.const C⟩

instance rightlimit_ident
  : AutoRightLimit Ident x₀ True x₀
:= ⟨fun _ => RightLimitExprRule.ident⟩

instance rightlimit_abs
  : AutoRightLimit Abs x₀ True |x₀|
:= ⟨fun _ => RightLimitExprRule.abs⟩

instance rightlimit_sqrt
  : AutoRightLimit Sqrt x₀ (x₀ ≥ 0) √x₀
:= ⟨RightLimitExprRule.sqrt⟩

instance rightlimit_power {a : ℝ}
  : AutoRightLimit (Power a) x₀ (a > 0 ∧ x₀ ≥ 0) (x₀ ^ a)
:= ⟨fun h => RightLimitExprRule.power a h.1 h.2⟩

instance rightlimit_exp
  : AutoRightLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => RightLimitExprRule.exp⟩

instance rightlimit_expb {a : ℝ}
  : AutoRightLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => RightLimitExprRule.expb a h⟩

instance rightlimit_log
  : AutoRightLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨RightLimitExprRule.ln⟩

instance rightlimit_logb {a : {x : ℝ // x > 0 ∧ x ≠ 1}}
  : AutoRightLimit (Logb a) x₀ (x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => RightLimitExprRule.logb a h⟩

instance rightlimit_sin
  : AutoRightLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => RightLimitExprRule.sin⟩

instance rightlimit_cos
  : AutoRightLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => RightLimitExprRule.cos⟩

instance rightlimit_tan
  : AutoRightLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨RightLimitExprRule.tan⟩

instance rightlimit_cot
  : AutoRightLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨RightLimitExprRule.cot⟩

instance rightlimit_sec
  : AutoRightLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨RightLimitExprRule.sec⟩

instance rightlimit_csc
  : AutoRightLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨RightLimitExprRule.csc⟩

instance rightlimit_sinh
  : AutoRightLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => RightLimitExprRule.sinh⟩

instance rightlimit_cosh
  : AutoRightLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => RightLimitExprRule.cosh⟩

instance rightlimit_tanh
  : AutoRightLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => RightLimitExprRule.tanh⟩

instance rightlimit_coth
  : AutoRightLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨RightLimitExprRule.coth⟩

instance rightlimit_sech
  : AutoRightLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => RightLimitExprRule.sech⟩

instance rightlimit_csch
  : AutoRightLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨RightLimitExprRule.csch⟩

instance rightlimit_arcsin
  : AutoRightLimit Arcsin x₀ (x₀ ≥ -1 ∧ x₀ < 1) (Real.arcsin x₀)
:= ⟨RightLimitExprRule.arcsin⟩

instance rightlimit_arccos
  : AutoRightLimit Arccos x₀ (x₀ ≥ -1 ∧ x₀ < 1) (Real.arccos x₀)
:= ⟨RightLimitExprRule.arccos⟩

instance rightlimit_arctan
  : AutoRightLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => RightLimitExprRule.arctan⟩

instance rightlimit_arccot
  : AutoRightLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => RightLimitExprRule.arccot⟩

instance rightlimit_arcsec
  : AutoRightLimit Arcsec x₀ (x₀ < -1 ∨ x₀ ≥ 1) (Real.arcsec x₀)
:= ⟨RightLimitExprRule.arcsec⟩

instance rightlimit_arccsc
  : AutoRightLimit Arccsc x₀ (x₀ < -1 ∨ x₀ ≥ 1) (Real.arccsc x₀)
:= ⟨RightLimitExprRule.arccsc⟩

end

section
variable {x₀ : ℝ} {f : RFunction} {cond : Prop} {val : ℝ}

lemma autoFuncLimit [AutoFuncLimit f x₀ cond val]
  : cond → lim x₀ f = the val
:= AutoFuncLimit.eq

lemma autoLeftLimit [AutoLeftLimit f x₀ cond val]
  : cond → lim₋ x₀ f = the val
:= AutoLeftLimit.eq

lemma autoRightLimit [AutoRightLimit f x₀ cond val]
  : cond → lim₊ x₀ f = the val
:= AutoRightLimit.eq

end


/-- Discharge dependent domain and continuity conditions for `lim_cont`. -/
syntax "auto_limit_side_condition" : tactic
macro_rules
| `(tactic| auto_limit_side_condition) => `(tactic|
  try solve
  | auto_side_condition
  | (simp only [RFunction.comp,
      mem_Ioo, mem_Icc, mem_Ioc, mem_Ico, mem_Iio, mem_Iic,
      mem_Ioi, mem_Ici, mem_Iii, mem_setOf_eq] <;> auto_side_condition)
  | (constructor <;> auto_limit_side_condition)
)

/-- **Limit Calculator (Based on Continuity)**

    __Usage__ `lim_cont`

    - Rewrites supported finite limits at real points in the goal, including
      - `FuncLimitExpr` (`lim x f`)
      - `LeftLimitExpr` (`lim₋ x f`)
      - `RightLimitExpr` (`lim₊ x f`)

    - `lim_cont` uses the registered `AutoFuncLimit`, `AutoLeftLimit` and
      `AutoRightLimit` instances for arithmetic operations, elementary functions
      and their compositions, then attempts to simplify and solve remaining goals.

    - Side conditions from the instances are combined by conjunction. The
      following are sufficient conditions used by the current instances:

      - `lim x f ≠ 0` for `lim x f⁻¹`
      - `lim x g ≠ 0` for `lim x (f / g)`
      - `x > 0` for `lim x sqrt` and `lim₋ x sqrt`
      - `x ≥ 0` for `lim₊ x sqrt`
      - `x > 0` for `lim x (pow a)` and `lim₋ x (pow a)`
      - `x > 0 ∨ (a ≥ 0 ∧ x = 0)` for `lim₊ x (pow a)`
      - `n ≥ 0 ∨ x ≠ 0` for `lim x (npow n)`, where `n : ℤ`
      - `n > 0 ∨ x ≠ 0` for `lim x (npow n)`, where `n : ℕ`
      - `a > 0` for `lim x (a ^ ·)`
      - `x > 0` for `lim x ln`
      - `x > 0 ∧ a > 0 ∧ a ≠ 1` for `lim x (log a)`
      - `cos x ≠ 0` for `lim x tan`
      - `sin x ≠ 0` for `lim x cot`
      - `cos x ≠ 0` for `lim x sec`
      - `sin x ≠ 0` for `lim x csc`
      - `x ≠ 0` for `lim x coth`
      - `x ≠ 0` for `lim x csch`
      - `x > -1 ∧ x < 1` for `lim x arcsin`
      - `x > -1 ∧ x ≤ 1` for `lim₋ x arcsin`
      - `x ≥ -1 ∧ x < 1` for `lim₊ x arcsin`
      - `x > -1 ∧ x < 1` for `lim x arccos`
      - `x > -1 ∧ x ≤ 1` for `lim₋ x arccos`
      - `x ≥ -1 ∧ x < 1` for `lim₊ x arccos`
      - `x < -1 ∨ x > 1` for `lim x arcsec`
      - `x ≤ -1 ∨ x > 1` for `lim₋ x arcsec`
      - `x < -1 ∨ x ≥ 1` for `lim₊ x arcsec`
      - `x < -1 ∨ x > 1` for `lim x arccsc`
      - `x ≤ -1 ∨ x > 1` for `lim₋ x arccsc`
      - `x < -1 ∨ x ≥ 1` for `lim₊ x arccsc`

    - Side conditions will be discharged by:
      - `trivial`
      - `tauto`
      - `positivity`
      - `norm_num`
      - `nlinarith`

    - Finally, `lim_cont` tries to close the goal with some built-in tactics.

    __Examples__
    ```lean
    variable {x : ℝ}
    example
      : lim 1 (fun t ↦ ln t / t) = the 0
    := by lim_cont
    example
      : lim x (fun t ↦ exp (sin t + cos t)) = the (exp (sin x + cos x))
    := by lim_cont
    example (_ : x ≠ 0)
      : lim x (fun t ↦ t⁻¹ + t) = the ((x ^ 2 + 1) / x)
    := by lim_cont
    example
      : lim₊ 0 sqrt = the 0
    := by lim_cont
    example
      : lim₋ 1 arcsin = the (arcsin 1)
    := by lim_cont
    ```
-/
macro "lim_cont" : tactic => `(tactic| focus
  intros
  try elementary_simp
  simp (discharger := auto_limit_side_condition) only
    [autoFuncLimit, autoLeftLimit, autoRightLimit]
  try expr_simp
  try auto_solver
)

script_macro «lim_cont» "lim_cont" => `(tactic| lim_cont)
script_info «lim_cont» {
  templates := [{
    lang := zh, tag := "连续性",
    content := ""
  }, {
    lang := en, tag := "cont",
    content := ""
  }]
}

end Calculus_21

/-

section

example
  : lim 1 (rfun x ↦ Real'.log x / x) = the 0
:= by lim_cont
example (x₀ : ℝ)
  : lim x₀ (rfun x ↦ exp1 ^ (Real'.sin x + Real'.cos x)) = the (exp1 ^ (Real.sin x₀ + Real.cos x₀))
:= by lim_cont
example (x₀ : ℝ) (_ : x₀ ≠ 0)
  : lim x₀ (rfun x ↦ x⁻¹ + x) = the ((x₀ ^ 2 + 1) / x₀)
:= by lim_cont
example
  : lim₊ 0 Sqrt = the 0
:= by lim_cont
example
  : lim₋ 1 Arcsin = the (arcsin 1)
:= by lim_cont

end

/-! # 从 Test/Overall.lean 迁移的 `lim_cont` 测试 -/

section
variable {x a b C : ℝ} {n : ℤ}

-- 基本函数。

example
  : lim x (Const C) = the C
:= by lim_cont

example
  : lim x (Const 5) = the 5
:= by lim_cont

example
  : lim x Ident = the x
:= by lim_cont

example
  : lim x Ident = the x
:= by lim_cont

example
  : lim x (-ᵈIdent) = the (-x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (¹/Ident) = the x⁻¹
:= by lim_cont

example
  : lim x Abs = the |x|
:= by lim_cont

example (_ : x > 0)
  : lim x Sqrt = the √x
:= by lim_cont

example (_ : a > 0) (_ : x > 0)
  : lim x (Ident ^ᵈ Const a) = the (Power ⟨a, by grind⟩ ⟨x, by grind⟩)
:= by lim_cont

example
  : lim x Exp = the (Real.exp x)
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩) = the (a ^ x)
:= by lim_cont

example (_ : x > 0)
  : lim x Ln = the (Real.log x)
:= by lim_cont

example (h_a : a > 0 ∧ a ≠ 1) (_ : x > 0)
  : lim x (Log ⟨a, h_a⟩) = the (Real.log x / Real.log a)
:= by lim_cont

example
  : lim x Sin = the (Real.sin x)
:= by lim_cont

example
  : lim x Cos = the (Real.cos x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x Tan = the (Real.tan x)
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x Cot = the (Real.cot x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x Sec = the ((Real.cos x)⁻¹)
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x Csc = the ((Real.sin x)⁻¹)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arcsin = the (Real.arcsin x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arccos = the (Real.arccos x)
:= by lim_cont

example
  : lim x Arctan = the (Real.arctan x)
:= by lim_cont

example
  : lim x Arccot = the (π / 2 - Real.arctan x)
:= by lim_cont

example (_ : x < -1 ∨ x > 1)
  : lim x Arcsec = the (Real.arccos x⁻¹)
:= by lim_cont

example (_ : x < -1 ∨ x > 1)
  : lim x Arccsc = the (Real.arcsin x⁻¹)
:= by lim_cont

example
  : lim x Sinh = the (Real.sinh x)
:= by lim_cont

example
  : lim x Cosh = the (Real.cosh x)
:= by lim_cont

example
  : lim x Tanh = the (Real.tanh x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x Coth = the ((Real.tanh x)⁻¹)
:= by lim_cont

example
  : lim x Sech = the ((Real.cosh x)⁻¹)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x Csch = the ((Real.sinh x)⁻¹)
:= by lim_cont

-- 原 lambda 写法的独立测试。翻译后与部分基本函数用例重复，
-- 仍逐一保留，以对应原有测试。

example
  : lim x Sinh = the (Real.sinh x)
:= by lim_cont

example
  : lim x Cosh = the (Real.cosh x)
:= by lim_cont

example
  : lim x Tanh = the (Real.tanh x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arcsin = the (Real.arcsin x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arccos = the (Real.arccos x)
:= by lim_cont

example
  : lim x Arctan = the (Real.arctan x)
:= by lim_cont

example
  : lim x Abs = the |x|
:= by lim_cont

example (_ : x > 0)
  : lim x Sqrt = the √x
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (¹/Ident) = the (x⁻¹)
:= by lim_cont

example
  : lim x Exp = the (Real.exp x)
:= by lim_cont

example (_ : x > 0)
  : lim x Ln = the (Real.log x)
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩) = the (a ^ x)
:= by lim_cont

-- 算术运算。

example
  : lim x (Sin +ᵈ Cos) = the (Real.sin x + Real.cos x)
:= by lim_cont

example
  : lim x (Exp -ᵈ Ident) = the (Real.exp x - x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Ident *ᵈ Ln) = the (x * Real.log x)
:= by lim_cont

example (_ : x ≠ 0 ∧ Real.cos x ≠ 0)
  : lim x (Tan /ᵈ Ident) = the (Real.tan x / x)
:= by lim_cont

example
  : lim x (Ident +ᵈ Const 3) = the (x + 3)
:= by lim_cont

example
  : lim x ((2 : ℝ) •ᵈ Ident) = the (2 * x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Ident -ᵈ Sqrt) = the (x - √x)
:= by lim_cont

example
  : lim x (Exp *ᵈ Sin) = the (Real.exp x * Real.sin x)
:= by lim_cont

example
  : lim 1 (Ln /ᵈ Ident) = the 0
:= by lim_cont

example
  : lim x (Ident ^ᵈ (2 : ℕ) +ᵈ (5 : ℝ) •ᵈ Ident +ᵈ Const 6) = the (x ^ 2 + 5*x + 6)
:= by lim_cont

example (_ : x - 1 ≠ 0)
  : lim x ((Ident +ᵈ Const 1) /ᵈ (Ident -ᵈ Const 1)) = the ((x + 1) / (x - 1))
:= by lim_cont

example
  : lim x (a •ᵈ Sin +ᵈ C •ᵈ Cos) = the (a * Real.sin x + C * Real.cos x)
:= by lim_cont

example
  : lim x (Abs +ᵈ Ident) = the (|x| + x)
:= by lim_cont

example
  : lim x (Ident ^ᵈ (3 : ℕ) -ᵈ (2 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ)) +ᵈ Ident) = the (x ^ 3 - 2*x ^ 2 + x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x (Arcsin +ᵈ Arccos) = the (Real.arcsin x + Real.arccos x)
:= by lim_cont

example
  : lim x (Sinh +ᵈ Cosh) = the (Real.exp x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Exp +ᵈ Expow ⟨2, by norm_num⟩) = the (Real.exp x + 2 ^ x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Log ⟨10, by norm_num⟩ *ᵈ Ln) = the ((Real.log x / Real.log 10) * Real.log x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x ((¹/Ident) +ᵈ Ident) = the ((x ^ 2 + 1) / x)
:= by lim_cont

example (_ : Real.cos x ≠ 0) (_ : Real.sin x ≠ 0)
  : lim x (Sec *ᵈ Csc) = the ((Real.cos x)⁻¹ * (Real.sin x)⁻¹)
:= by lim_cont

-- 复合运算。

example
  : lim x (Exp ∘ᵈ Sin) = the (Real.exp (Real.sin x))
:= by lim_cont

example (_ : Real.cos x > 0)
  : lim x (Ln ∘ᵈ Cos) = the (Real.log (Real.cos x))
:= by lim_cont

example
  : lim x (Sqrt ∘ᵈ Exp) = the (√(Real.exp x))
:= by lim_cont

example (_ : x > 0)
  : lim x (Abs ∘ᵈ Ln) = the (|Real.log x|)
:= by lim_cont

example
  : lim x (Sin ∘ᵈ Ident) = the (Real.sin x)
:= by lim_cont

example
  : lim x (Cos ∘ᵈ (Ident ^ᵈ (2 : ℕ))) = the (Real.cos (x ^ 2))
:= by lim_cont

example (_ : x > 0 ∧ Real.cos √x ≠ 0)
  : lim x (Tan ∘ᵈ Sqrt) = the (Real.tan √x)
:= by lim_cont

example (_ : Real.exp x > -1 ∧ Real.exp x < 1)
  : lim x (Arcsin ∘ᵈ Exp) = the (Real.arcsin (Real.exp x))
:= by lim_cont

example (_ : x > 0 ∧ Real.log x > -1 ∧ Real.log x < 1)
  : lim x (Arccos ∘ᵈ Ln) = the (Real.arccos (Real.log x))
:= by lim_cont

example
  : lim x (Arctan ∘ᵈ Ident) = the (Real.arctan x)
:= by lim_cont

example
  : lim x (Sinh ∘ᵈ Cosh) = the (Real.sinh (Real.cosh x))
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (Log ⟨2, by norm_num⟩ ∘ᵈ Abs) = the (Real.log |x| / Real.log 2)
:= by lim_cont

example
  : lim x (Expow ⟨3, by norm_num⟩ ∘ᵈ Sin) = the (3 ^ Real.sin x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x ((Ident ^ᵈ (3 : ℕ)) ∘ᵈ Tan) = the (Real.tan x ^ 3)
:= by lim_cont

example
  : lim x ((Const C +ᵈ Ident) ∘ᵈ Cos) = the (C + Real.cos x)
:= by lim_cont

example
  : lim x ((-ᵈIdent) ∘ᵈ Cos) = the (-Real.cos x)
:= by lim_cont

-- 原测试没有 Real.sin x ≠ 0 的假设。表达式可以翻译，
-- 但不补充原测试缺少的条件，因此保留为可能失败的用例。

example
  : lim x ((¹/Ident) ∘ᵈ Sin) = the ((Real.sin x)⁻¹)
:= by lim_cont

example (_ : Real.cos x ≠ 0 ∧ Real.cos (Real.tan x) ≠ 0)
  : lim x (Sec ∘ᵈ Tan) = the ((Real.cos (Real.tan x))⁻¹)
:= by lim_cont

example (_ : Real.sin x ≠ 0 ∧ Real.sin (Real.cot x) ≠ 0)
  : lim x (Csc ∘ᵈ Cot) = the ((Real.sin (Real.cot x))⁻¹)
:= by lim_cont

example (_ : x > 0)
  : lim x (Sqrt ∘ᵈ Sqrt) = the (√(√x))
:= by lim_cont

example
  : lim x (Exp ∘ᵈ Exp) = the (Real.exp (Real.exp x))
:= by lim_cont

-- 多层复合与复合算术。

example
  : lim x (Exp ∘ᵈ (Sin +ᵈ Cos)) = the (Real.exp (Real.sin x + Real.cos x))
:= by lim_cont

example
  : lim x (Ln ∘ᵈ (Ident ^ᵈ (2 : ℕ) +ᵈ Const 1)) = the (Real.log (x ^ 2 + 1))
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x (Sqrt ∘ᵈ (Const 1 -ᵈ Ident ^ᵈ (2 : ℕ))) = the (√(1 - x ^ 2))
:= by lim_cont

example (_ : n > 0)
  : lim x ((Sin ^ᵈ n) *ᵈ (Cos ^ᵈ n)) = the ((Real.sin x)^n * (Real.cos x)^n)
:= by lim_cont

example
  : lim x (Ident *ᵈ (Exp ∘ᵈ (-ᵈIdent))) = the (x * Real.exp (-x))
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x (Log ⟨2, by norm_num⟩ ∘ᵈ (Abs ∘ᵈ Sin)) = the (Real.log (|Real.sin x|) / Real.log 2)
:= by lim_cont

example
  : lim x ((Ident +ᵈ Const a) ^ᵈ (5 : ℕ)) = the ((x + a) ^ 5)
:= by lim_cont

example (_ : a ≠ 0) (_ : x / a > -1 ∧ x / a < 1)
  : lim x (Arcsin ∘ᵈ (Ident /ᵈ Const a)) = the (Real.arcsin (x / a))
:= by lim_cont

example
  : lim x (Arctan ∘ᵈ Exp) = the (Real.arctan (Real.exp x))
:= by lim_cont

example (_ : x > 0)
  : lim x (Cosh ∘ᵈ Ln) = the (Real.cosh (Real.log x))
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩ ∘ᵈ (b •ᵈ Ident)) = the (a ^ (b * x))
:= by lim_cont

example (_ : π > 0)
  : lim x ((1 / √(2 * π)) •ᵈ (Exp ∘ᵈ ((-ᵈ(Ident ^ᵈ (2 : ℕ))) /ᵈ Const 2))) = the (1 / √(2 * π) * Exp ⟨(-x ^ 2 / 2), mem_Iii _⟩)
:= by lim_cont

-- 同样使用函数幂表示任意实指数 a，保留原有 x > 0 的条件。

example (_ : x > 0)
  : lim x (Ln /ᵈ (Ident ^ᵈ Const a)) = the ((Real.log x) / (x ^ a))
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x (Sin ∘ᵈ (Cos ∘ᵈ Tan)) = the (Real.sin (Real.cos (Real.tan x)))
:= by lim_cont

example
  : lim x ((Abs ∘ᵈ (Ident ^ᵈ (3 : ℕ) -ᵈ Ident)) /ᵈ (Ident ^ᵈ (2 : ℕ) +ᵈ Const 1)) = the (|x ^ 3 - x| / (x ^ 2 + 1))
:= by lim_cont

end


/-! ## 原综合测试中使用 `lim_cont` 的用例 -/

-- 下列两个用例的极限表达式均已翻译，但原证明还使用了
-- lim_equiv、lim_congr、lim_luo。其中 Luo 模块依赖 Cont，不能在这里
-- 反向导入来恢复原证明；保留这些待适配的证明流程，不调整策略实现。

example
  : lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Sin))
      = the (3 / 2)
:= calc
      lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Sin))
    = lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Ident))
        := by lim_equiv
  _ = lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident ^ᵈ (2 : ℕ)))
        := by lim_congr 1; ring
  _ =? lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((2 : ℝ) •ᵈ Ident)) -ᵈ (-ᵈSin))
        /ᵈ ((2 : ℝ) •ᵈ Ident))
        := by lim_luo
  _ = lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((2 : ℝ) •ᵈ Ident)) +ᵈ Sin)
        /ᵈ ((2 : ℝ) •ᵈ Ident))
        := by lim_congr 1; ring
  _ =? lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((4 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ))))
        +ᵈ (2 : ℝ) •ᵈ (Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) +ᵈ Cos) /ᵈ Const 2)
        := by lim_luo
  _ = the (3 / 2)
        := by lim_cont

example
  : lim 1 (((Arcsin ∘ᵈ (Ident ^ᵈ (2 : ℕ) -ᵈ Const 1))
        *ᵈ ((Exp ∘ᵈ (Ident -ᵈ Const 1)) -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln)) = the 2
:= calc
      lim 1 (((Arcsin ∘ᵈ (Ident ^ᵈ (2 : ℕ) -ᵈ Const 1))
        *ᵈ ((Exp ∘ᵈ (Ident -ᵈ Const 1)) -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln))
    = lim 1 (((Ident ^ᵈ (2 : ℕ) -ᵈ Const 1) *ᵈ (Ident -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln))
        := by lim_equiv
  _ = lim 1 ((Ident ^ᵈ (2 : ℕ) -ᵈ Const 1) /ᵈ Ln)
        := by lim_congr 1; field
  _ =? lim 1 (((2 : ℝ) •ᵈ Ident) /ᵈ (¹/Ident))
        := by lim_luo
  _ = lim 1 ((2 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ)))
        := by lim_congr 1; field
  _ = the 2
        := by lim_cont

-/
