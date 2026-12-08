/-
    «Calculus_21».Function.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude


#page sub title "Definition of RFunction"

/-- Real-valued function with domain -/
abbrev RFunction (Df : RSet) :=
  {x // x ∈ Df} → ℝ

abbrev RFunction' (Da Df : RSet) :=
  {a // a ∈ Da} → RFunction Df

def totalF (f : ℝ → ℝ) : RFunction Iii := fun x ↦ f x


#page sub title "RFunction Operations"

namespace RFunction
variable {Df Dg : RSet} (k : ℝ) (f : RFunction Df) (g : RFunction Dg)

/-- Scalar multiplication of real-valued function. -/
def smul : RFunction Df :=
  fun x ↦ k * f x

/-- Addition of real-valued function. -/
def add : RFunction <| Df ∩ Dg :=
  fun x ↦ f ⟨x, x.property.1⟩ + g ⟨x, x.property.2⟩

/-- Negation of real-valued function. -/
def neg : RFunction Df :=
  fun x ↦ - f x

/-- Subtraction of real-valued function. -/
def sub : RFunction <| Df ∩ Dg :=
  fun x ↦ f ⟨x, x.property.1⟩ - g ⟨x, x.property.2⟩

/-- Multiplication of real-valued function. -/
def mul : RFunction <| Df ∩ Dg :=
  fun x ↦ f ⟨x, x.property.1⟩ * g ⟨x, x.property.2⟩

/-- Multiplicative inverse of real-valued function. -/
noncomputable def inv : RFunction <| {x | ∃ hx : x ∈ Df, f ⟨x, hx⟩ ≠ 0} :=
  fun x ↦ (f ⟨x, x.property.1⟩)⁻¹

/-- Division of real-valued function. -/
noncomputable def div : RFunction <| Df ∩ {x | ∃ hx : x ∈ Dg, g ⟨x, hx⟩ ≠ 0} :=
  fun x ↦ f ⟨x, x.property.1⟩ / g ⟨x, x.property.2.1⟩

/-- Multiplicative exponentiation of real-valued function. -/
noncomputable def pow : RFunction <| Dg ∩ {x | ∃ hx : x ∈ Df, 0 < f ⟨x, hx⟩} :=
  fun x ↦ f ⟨x, x.property.2.1⟩ ^ g ⟨x, x.property.1⟩

/-- Composition of real-valued function. -/
def comp : RFunction <| {x | ∃ hx : x ∈ Dg, g ⟨x, hx⟩ ∈ Df} :=
  fun x ↦ f ⟨g ⟨x, x.property.1⟩, x.property.2⟩

instance : DHSMul ℝ (RFunction Df)
  (fun _ _ => RFunction Df) := ⟨smul⟩
instance : DHAdd (RFunction Df) (RFunction Dg)
  (fun _ _ => RFunction <| Df ∩ Dg) := ⟨add⟩
instance : DNeg (RFunction Df)
  (fun _ => RFunction Df) := ⟨neg⟩
instance : DHSub (RFunction Df) (RFunction Dg)
  (fun _ _ => RFunction <| Df ∩ Dg) := ⟨sub⟩
instance : DHMul (RFunction Df) (RFunction Dg)
  (fun _ _ => RFunction <| Df ∩ Dg) := ⟨mul⟩
noncomputable instance : DHPow (RFunction Df) ℕ
  (fun _ _ => RFunction Df) := ⟨fun a n x ↦ NPow.npow n (a x)⟩
noncomputable instance : DHPow (RFunction Df) ℤ
  (fun _ _ => RFunction Df) := ⟨fun a n x ↦ ZPow.zpow n (a x)⟩
noncomputable instance : DInv (RFunction Df)
  (fun f => RFunction <| {x | ∃ hx : x ∈ Df, f ⟨x, hx⟩ ≠ 0}) := ⟨inv⟩
noncomputable instance : DHDiv (RFunction Df) (RFunction Dg)
  (fun _ g => RFunction <| Df ∩ {x | ∃ hx : x ∈ Dg, g ⟨x, hx⟩ ≠ 0}) := ⟨div⟩
noncomputable instance : DHPow (RFunction Df) (RFunction Dg)
  (fun f _ => RFunction <| Dg ∩ {x | ∃ hx : x ∈ Df, 0 < f ⟨x, hx⟩}) := ⟨pow⟩
instance : DHComp (RFunction Df) (RFunction Dg)
  (fun _ g => RFunction <| {x | ∃ hx : x ∈ Dg, g ⟨x, hx⟩ ∈ Df}) := ⟨comp⟩

end RFunction


#page sub title "Fundamental Functions"

/-- Real-valued constant function. -/
def Const (C : ℝ) : RFunction Iii :=
  fun _ ↦ C

/-- Real-valued identity function. -/
def Ident : RFunction Iii :=
  fun x ↦ x

/-- Real-valued absolute value function. -/
def Abs : RFunction Iii :=
  fun x ↦ |x|

/-- Real-valued square root function. -/
noncomputable def Sqrt : RFunction (Ici 0) :=
  fun x ↦ √x

/-- Real-valued power function with positive exponent. -/
noncomputable def Power : RFunction' (Ioi 0) (Ici 0) :=
  fun a x ↦ Real.rpow x a

/-- Real-valued power function with non-positive exponent. -/
noncomputable def Power' : RFunction' (Iic 0) (Ioi 0) :=
  fun a x ↦ Real.rpow x a

/-- Real-valued natural power function. -/
noncomputable def NPower (n : ℕ) : RFunction Iii :=
  fun x ↦ ZPow.zpow n x

/-- Real-valued integral power function. -/
noncomputable def ZPower (n : ℤ) : RFunction {x | x ≠ 0} :=
  fun x ↦ ZPow.zpow n x

/-- Real-valued natural exponential function. -/
noncomputable def Exp : RFunction Iii :=
  fun x ↦ Real.exp x

/-- Real-valued exponential function.
When `a = 1`, it degenerates into a constant function. -/
noncomputable def Expow : RFunction' (Ioi 0) Iii :=
  fun a x ↦ Real.rpow a x

/-- Real-valued natural logarithm function. -/
noncomputable def Ln : RFunction (Ioi 0) :=
  fun x ↦ Real.log x

/-- Real-valued logarithm function. -/
noncomputable def Log : RFunction' {a | a > 0 ∧ a ≠ 1} (Ioi 0) :=
  fun a x ↦ Real.log x / Real.log a

/-- Real-valued sine function. -/
noncomputable def Sin : RFunction Iii :=
  fun x ↦ Real.sin x

/-- Real-valued cosine function. -/
noncomputable def Cos : RFunction Iii :=
  fun x ↦ Real.cos x

/-- Real-valued tangent function. -/
noncomputable def Tan : RFunction {x | Real.cos x ≠ 0} :=
  fun x ↦ Real.tan x

/-- Real-valued cotangent function. -/
noncomputable def Cot : RFunction {x | Real.sin x ≠ 0} :=
  fun x ↦ Real.cot x

/-- Real-valued secant function. -/
noncomputable def Sec : RFunction {x | Real.cos x ≠ 0} :=
  fun x ↦ (Real.cos x)⁻¹

/-- Real-valued cosecant function. -/
noncomputable def Csc : RFunction {x | Real.sin x ≠ 0} :=
  fun x ↦ (Real.sin x)⁻¹

/-- Real-valued hyp-sine function. -/
noncomputable def Sinh : RFunction Iii :=
  fun x ↦ Real.sinh x

/-- Real-valued hyp-cosine function. -/
noncomputable def Cosh : RFunction Iii :=
  fun x ↦ Real.cosh x

/-- Real-valued hyp-tangent function. -/
noncomputable def Tanh : RFunction Iii :=
  fun x ↦ Real.tanh x

/-- Real-valued hyp-cotangent function. -/
noncomputable def Coth : RFunction {x | x ≠ 0} :=
  fun x ↦ (Real.tanh x)⁻¹

/-- Real-valued hyp-secant function. -/
noncomputable def Sech : RFunction Iii :=
  fun x ↦ (Real.cosh x)⁻¹

/-- Real-valued hyp-cosecant function. -/
noncomputable def Csch : RFunction {x | x ≠ 0} :=
  fun x ↦ (Real.sinh x)⁻¹

/-- Real-valued arc-sine function. -/
noncomputable def Arcsin : RFunction (Icc (-1) 1) :=
  fun x ↦ Real.arcsin x

/-- Real-valued arc-cosine function. -/
noncomputable def Arccos : RFunction (Icc (-1) 1) :=
  fun x ↦ Real.arccos x

/-- Real-valued arc-tangent function. -/
noncomputable def Arctan : RFunction Iii :=
  fun x ↦ Real.arctan x

/-- Real-valued arc-cotangent function. -/
noncomputable def Arccot : RFunction Iii :=
  fun x ↦ π / 2 - Real.arctan x

/-- Real-valued arc-secant function. -/
noncomputable def Arcsec : RFunction (Iic (-1) ∪ Ici 1) :=
  fun x ↦ Real.arccos x⁻¹

/-- Real-valued arc-cosecant function. -/
noncomputable def Arccsc : RFunction (Iic (-1) ∪ Ici 1) :=
  fun x ↦ Real.arcsin x⁻¹

macro "unfold_func" : tactic => `(tactic|
  dsimp only [
    Const, Ident, Abs, Sqrt, Power, Power', NPower, ZPower, Exp, Expow, Ln, Log,
    Sin, Cos, Tan, Cot, Sec, Csc, Sinh, Cosh, Tanh, Coth, Sech, Csch,
    Arcsin, Arccos, Arctan, Arccot, Arcsec, Arccsc
  ]
)

/-! # Identities of Fundamental Functions -/

/-
/-- Exponential function written using the natural exponential function. -/
lemma Expow_eq {a : ℝ} (h_a : 0 < a) :
    Exp ⊙ (Const (ln a) * Ident) = Expow a := by
  apply RFunction.ext
  · funext x
    simp only [Function_Comp, Exp, Const, Ident, Function.comp_apply, Expow]
    exact (Real.rpow_def_of_pos h_a x).symm
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | True} ↔ x ∈ Iii
    simp

/-- Logarithm written as a quotient of natural logarithms. -/
lemma Log_eq {a : ℝ} (h_a : 0 < a) (h_a_ne_one : a ≠ 1) :
    Ln / Const (ln a) = Log a := by
  have h_log_ne : ln a ≠ 0 := by
    change Real.log a ≠ 0
    rw [Real.log_ne_zero]
    exact ⟨h_a.ne', h_a_ne_one, by linarith⟩
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Ioi 0 ∩ Iii ∩ {x | ln a ≠ 0} ↔ x ∈ Ioi 0
    simp [h_log_ne]

/-- Tangent written as sine divided by cosine. -/
lemma Tan_eq : Sin / Cos = Tan := by
  apply RFunction.ext
  · funext x
    exact (Real.tan_eq_sin_div_cos x).symm
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | cos x ≠ 0} ↔ cos x ≠ 0
    simp

/-- Cotangent written as cosine divided by sine. -/
lemma Cot_eq : Cos / Sin = Cot := by
  apply RFunction.ext
  · funext x
    exact (Real.cot_eq_cos_div_sin x).symm
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | sin x ≠ 0} ↔ sin x ≠ 0
    simp

/-- Secant written as the reciprocal of cosine. -/
lemma Sec_eq : Const 1 / Cos = Sec := by
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | cos x ≠ 0} ↔ cos x ≠ 0
    simp

/-- Cosecant written as the reciprocal of sine. -/
lemma Csc_eq : Const 1 / Sin = Csc := by
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | sin x ≠ 0} ↔ sin x ≠ 0
    simp

/-- Hyperbolic sine written using exponentials. -/
lemma Sinh_eq : (2 : ℝ)⁻¹ • (Exp - Exp ⊙ (-Ident)) = Sinh := by
  apply RFunction.ext
  · funext x
    change (2 : ℝ)⁻¹ * (exp x - exp (-x)) = sinh x
    rw [Real.sinh_eq]
    ring
  · ext x
    change (x ∈ Iii ∧ (x ∈ Iii ∧ True)) ↔ x ∈ Iii
    simp

/-- Hyperbolic cosine written using exponentials. -/
lemma Cosh_eq : (2 : ℝ)⁻¹ • (Exp + Exp ⊙ (-Ident)) = Cosh := by
  apply RFunction.ext
  · funext x
    change (2 : ℝ)⁻¹ * (exp x + exp (-x)) = cosh x
    rw [Real.cosh_eq]
    ring
  · ext x
    change (x ∈ Iii ∧ (x ∈ Iii ∧ True)) ↔ x ∈ Iii
    simp

/-- Hyperbolic tangent written as hyperbolic sine divided by cosine. -/
lemma Tanh_eq : Sinh / Cosh = Tanh := by
  apply RFunction.ext
  · funext x
    exact (Real.tanh_eq_sinh_div_cosh x).symm
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | cosh x ≠ 0} ↔ x ∈ Iii
    simp [(Real.cosh_pos x).ne']

/-- Hyperbolic sine is nonzero exactly away from the origin. -/
lemma Sinh_ne_zero_iff {x : ℝ} : sinh x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h_sinh h_x
    subst x
    exact h_sinh (by simp [Real.sinh_eq])
  · intro h_x h_sinh
    rw [Real.sinh_eq] at h_sinh
    have h_exp : exp x = exp (-x) := by linarith
    have h_x_neg : x = -x := Real.exp_injective h_exp
    exact h_x (by linarith)

/-- Hyperbolic tangent is nonzero exactly away from the origin. -/
lemma Tanh_ne_zero_iff {x : ℝ} : tanh x ≠ 0 ↔ x ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  simp [(Real.cosh_pos x).ne', Sinh_ne_zero_iff]

/-- Hyperbolic cotangent written as the reciprocal of hyperbolic tangent. -/
lemma Coth_eq : Const 1 / Tanh = Coth := by
  apply RFunction.ext
  · rfl
  · ext x
    simp only [HDiv.hDiv, Div.div, Const, Tanh, Coth, Set.mem_inter_iff,
      Set.mem_univ, true_and, Set.mem_setOf_eq]
    exact Tanh_ne_zero_iff

/-- Hyperbolic secant written as the reciprocal of hyperbolic cosine. -/
lemma Sech_eq : Const 1 / Cosh = Sech := by
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | cosh x ≠ 0} ↔ x ∈ Iii
    simp [(Real.cosh_pos x).ne']

/-- Hyperbolic cosecant written as the reciprocal of hyperbolic sine. -/
lemma Csch_eq : Const 1 / Sinh = Csch := by
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Iii ∩ Iii ∩ {x | sinh x ≠ 0} ↔ x ≠ 0
    simp [Sinh_ne_zero_iff]

/-- Arccosine written using arcsine. -/
lemma Arccos_eq : Const (π / 2) - Arcsin = Arccos := by
  apply RFunction.ext
  · funext x
    exact (Real.arccos_eq_pi_div_two_sub_arcsin x).symm
  · ext x
    change x ∈ Iii ∩ Icc (-1) 1 ↔ x ∈ Icc (-1) 1
    simp

/-- Arccotangent written using arctangent. -/
lemma Arccot_eq : Const (π / 2) - Arctan = Arccot := by
  apply RFunction.ext
  · rfl
  · ext x
    change x ∈ Iii ∩ Iii ↔ x ∈ Iii
    simp

/-- Arcsecant written as arccosine composed with the reciprocal function. -/
lemma Arcsec_eq : Arccos ⊙ Ident⁻¹ = Arcsec := by
  apply RFunction.ext
  · rfl
  · ext x
    change ((x ∈ Iii ∩ {x | id x ≠ 0}) ∧ (id x)⁻¹ ∈ Icc (-1) 1) ↔
      x ∈ Iic (-1) ∪ Ici 1
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq, id_eq]
    exact inv_mem_Icc_iff

/-- Arccosecant written as arcsine composed with the reciprocal function. -/
lemma Arccsc_eq : Arcsin ⊙ Ident⁻¹ = Arccsc := by
  apply RFunction.ext
  · rfl
  · ext x
    change ((x ∈ Iii ∩ {x | id x ≠ 0}) ∧ (id x)⁻¹ ∈ Icc (-1) 1) ↔
      x ∈ Iic (-1) ∪ Ici 1
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_setOf_eq, id_eq]
    exact inv_mem_Icc_iff
-/

private lemma inv_mem_Icc_iff {x : ℝ} :
    x ≠ 0 ∧ x⁻¹ ∈ Icc (-1) 1 ↔ x ∈ Iic (-1) ∪ Ici 1 := by
  constructor
  · rintro ⟨h_x_ne, h_inv⟩
    have h_abs_pos : 0 < |x| := abs_pos.mpr h_x_ne
    have h_abs_inv : |x⁻¹| ≤ 1 := abs_le.mpr h_inv
    rw [abs_inv] at h_abs_inv
    have h_abs : 1 ≤ |x| := (inv_le_one₀ h_abs_pos).mp h_abs_inv
    rw [le_abs] at h_abs
    rcases h_abs with h_abs | h_abs
    · exact Or.inr h_abs
    · exact Or.inl (show x ≤ -1 by linarith)
  · intro h_x
    have h_abs : 1 ≤ |x| := by
      rw [le_abs]
      rcases h_x with h_x | h_x
      · change x ≤ -1 at h_x
        exact Or.inr (by linarith)
      · change 1 ≤ x at h_x
        exact Or.inl h_x
    have h_x_ne : x ≠ 0 := by
      intro h
      subst x
      norm_num at h_abs
    have h_abs_pos : 0 < |x| := abs_pos.mpr h_x_ne
    have h_abs_inv : |x⁻¹| ≤ 1 := by
      rw [abs_inv]
      exact (inv_le_one₀ h_abs_pos).mpr h_abs
    exact ⟨h_x_ne, abs_le.mp h_abs_inv⟩
