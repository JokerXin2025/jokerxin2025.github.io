/-
    «Calculus_21».Derivative.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Expr
import «Calculus_21».Limit.Elementary
import «Calculus_21».Limit.Tactics.Subst


/-

/-! # Derivative Calculation Rules -/

section
variable {x₀ D₁ D₂ : ℝ} {f g : ℝ → ℝ}

#page theorem DerivExprRule.smul
  : D (k • f) x₀ =. the k * D f x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ (k * f x - k * f x₀) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ k * ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. the k * lim x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D f x₀
          := rfl

theorem_info DerivExprRule.smul {
  name := "Left scalar multiplication rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "SMul"]
}

#page theorem DerivExprRule.smul'
  : D (f · * k) x₀ =. the k * D f x₀
:= script
  calc
    _  =  D (k • f) x₀
          := by lim_congr 1; func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D f x₀
          := smul

theorem_info DerivExprRule.smul' {
  name := "Right scalar multiplication rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "SMul"]
}

#page theorem LeftDerivExprRule.smul
  : D₋ (k • f) x₀ =. the k * D₋ f x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ (k * f x - k * f x₀) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ k * ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. the k * lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D₋ f x₀
          := rfl

theorem_info LeftDerivExprRule.smul {
  name := "Left scalar multiplication rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "SMul"]
}

#page theorem LeftDerivExprRule.smul'
  : D₋ (f · * k) x₀ =. the k * D₋ f x₀
:= script
  calc
    _  =  D₋ (k • f) x₀
          := by lim_congr 1; func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D₋ f x₀
          := smul

theorem_info LeftDerivExprRule.smul' {
  name := "Right scalar multiplication rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "SMul"]
}

#page theorem RightDerivExprRule.smul
  : D₊ (k • f) x₀ =. the k * D₊ f x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ (k * f x - k * f x₀) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ k * ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. the k * lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D₊ f x₀
          := rfl

theorem_info RightDerivExprRule.smul {
  name := "Left scalar multiplication rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "SMul"]
}

#page theorem RightDerivExprRule.smul'
  : D₊ (f · * k) x₀ =. the k * D₊ f x₀
:= script
  calc
    _  =  D₊ (k • f) x₀
          := by lim_congr 1; func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D₊ f x₀
          := smul

theorem_info RightDerivExprRule.smul' {
  name := "Right scalar multiplication rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "SMul"]
}

#page theorem Deriv.smul
  : Deriv F x₀ D₁ → Deriv (k • F) x₀ (k * D₁)
:= script
  intro h_F
  use_expr
  | expr =>
    change_to =.
    calc
      D (k • F).map x₀ =. the k * D F.map x₀
                          := DerivExprRule.smul
      _                =  the (k * D₁)
                          := by rw [h_F.toDerivExpr]; expr_simp
  | side =>
    obtain_exist ⟨δ, h_δ, h_dom⟩ := h_F.left
    exists δ with h_δ
    intro x h_x
    exact_proj h_dom h_x

theorem_info Deriv.smul {
  name := "Scalar multiplication rule for derivative",
  tags := ["Deriv", "SMul"]
}

#page theorem LeftDeriv.smul
  : LeftDeriv F x₀ D₁ → LeftDeriv (k • F) x₀ (k * D₁)
:= script
  intro h_F
  use_expr
  | expr =>
    change_to =.
    calc
      D₋ (k • F).map x₀  =. the k * D₋ F.map x₀
                            := LeftDerivExprRule.smul
      _                  =  the (k * D₁)
                            := by rw [h_F.toLeftDerivExpr]; expr_simp
  | side =>
    obtain_exist ⟨δ, h_δ, h_dom⟩ := h_F.left
    exists δ with h_δ
    intro x h_x
    exact_proj h_dom h_x

theorem_info LeftDeriv.smul {
  name := "Scalar multiplication rule for left derivative",
  tags := ["LeftDeriv", "SMul"]
}

#page theorem RightDeriv.smul
  : RightDeriv F x₀ D₁ → RightDeriv (k • F) x₀ (k * D₁)
:= script
  intro h_F
  use_expr
  | expr =>
    change_to =.
    calc
      D₊ (k • F).map x₀  =. the k * D₊ F.map x₀
                            := RightDerivExprRule.smul
      _                  =  the (k * D₁)
                            := by rw [h_F.toRightDerivExpr]; expr_simp
  | side =>
    obtain_exist ⟨δ, h_δ, h_dom⟩ := h_F.left
    exists δ with h_δ
    intro x h_x
    exact_proj h_dom h_x

theorem_info RightDeriv.smul {
  name := "Scalar multiplication rule for right derivative",
  tags := ["RightDeriv", "SMul"]
}

#page theorem DerivExprRule.add
  : D (f + g) x₀ =. D f x₀ + D g x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_add
    _  =  D f x₀ + D g x₀
          := rfl

theorem_info DerivExprRule.add {
  name := "Addition rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Add"]
}

#page theorem LeftDerivExprRule.add
  : D₋ (f + g) x₀ =. D₋ f x₀ + D₋ g x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_add
    _  =  D₋ f x₀ + D₋ g x₀
          := rfl

theorem_info LeftDerivExprRule.add {
  name := "Addition rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Add"]
}

#page theorem RightDerivExprRule.add
  : D₊ (f + g) x₀ =. D₊ f x₀ + D₊ g x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_add
    _  =  D₊ f x₀ + D₊ g x₀
          := rfl

theorem_info RightDerivExprRule.add {
  name := "Addition rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Add"]
}

theorem Deriv.add
  : Deriv F x₀ D₁ → Deriv G x₀ D₂ → Deriv (F + G) x₀ (D₁ + D₂)
:= script
  intro h_F h_G
  use_expr
  | expr =>
    change_to =.
    calc
      D (F + G).map x₀ =. D F.map x₀ + D G.map x₀
                          := DerivExprRule.add
      _                =  the (D₁ + D₂)
                          := by
                            rw [h_F.toDerivExpr, h_G.toDerivExpr]
                            expr_simp
  | side =>
    unpack_and ⟨h_nbhd₁, h⟩ := h_F
    obtain_exist ⟨δ₁, h_δ₁, h_dom₁⟩ := h_nbhd₁
    unpack_and ⟨h_nbhd₂, h⟩ := h_G
    obtain_exist ⟨δ₂, h_δ₂, h_dom₂⟩ := h_nbhd₂
    exists min δ₁ δ₂ with lt_min h_δ₁ h_δ₂
    intro x h_x
    unpack_and ⟨h_x_lower, h_x_upper, h_x_ne_x₀⟩ := h_x
    split_and
    | left =>
      claim h_x₁ : x ∈ Nbhd x₀ δ₁
      | proof =>
        split_and!
        · grind [min_le_left δ₁ δ₂]
        · grind [min_le_left δ₁ δ₂]
        · exact h_x_ne_x₀
      have h_dom := h_dom₁ h_x₁
      exact_proj h_dom
    | right =>
      claim h_x₂ : x ∈ Nbhd x₀ δ₂
      | proof =>
        split_and!
        · grind [min_le_right δ₁ δ₂]
        · grind [min_le_right δ₁ δ₂]
        · exact h_x_ne_x₀
      have h_dom := h_dom₂ h_x₂
      exact_proj h_dom

theorem_info Deriv.add {
  name := "Addition rule for derivative",
  tags := ["Deriv", "Add"]
}

theorem LeftDeriv.add
  : LeftDeriv F x₀ D₁ → LeftDeriv G x₀ D₂ → LeftDeriv (F + G) x₀ (D₁ + D₂)
:= sorry

theorem_info LeftDeriv.add {
  name := "Addition rule for left derivative",
  tags := ["LeftDeriv", "Add"]
}

theorem RightDeriv.add
  : RightDeriv F x₀ D₁ → RightDeriv G x₀ D₂ → RightDeriv (F + G) x₀ (D₁ + D₂)
:= sorry

theorem_info RightDeriv.add {
  name := "Addition rule for right derivative",
  tags := ["RightDeriv", "Add"]
}

#page theorem DerivExprRule.neg
  : D (-f) x₀ =. - D f x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. - lim x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_neg
    _  =  - D f x₀
          := rfl

theorem_info DerivExprRule.neg {
  name := "Negation rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Neg"]
}

#page theorem LeftDerivExprRule.neg
  : D₋ (-f) x₀ =. - D₋ f x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. - lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_neg
    _  =  - D₋ f x₀
          := rfl

theorem_info LeftDerivExprRule.neg {
  name := "Negation rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Neg"]
}

#page theorem RightDerivExprRule.neg
  : D₊ (-f) x₀ =. - D₊ f x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; grind
    _  =. - lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_neg
    _  =  - D₊ f x₀
          := rfl

theorem_info RightDerivExprRule.neg {
  name := "Negation rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Neg"]
}

theorem Deriv.neg
  : Deriv F x₀ D₁ → Deriv (-F) x₀ (-D₁)
:= sorry

theorem_info Deriv.neg {
  name := "Negation rule for derivative",
  tags := ["Deriv", "Neg"]
}

theorem LeftDeriv.neg
  : LeftDeriv F x₀ D₁ → LeftDeriv (-F) x₀ (-D₁)
:= sorry

theorem_info LeftDeriv.neg {
  name := "Negation rule for left derivative",
  tags := ["LeftDeriv", "Neg"]
}

theorem RightDeriv.neg
  : RightDeriv F x₀ D₁ → RightDeriv (-F) x₀ (-D₁)
:= sorry

theorem_info RightDeriv.neg {
  name := "Negation rule for right derivative",
  tags := ["RightDeriv", "Neg"]
}

#page theorem DerivExprRule.sub
  : D (f - g) x₀ =. D f x₀ - D g x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_sub
    _  =  D f x₀ - D g x₀
          := rfl

theorem_info DerivExprRule.sub {
  name := "Subtraction rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sub"]
}

#page theorem LeftDerivExprRule.sub
  : D₋ (f - g) x₀ =. D₋ f x₀ - D₋ g x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_sub
    _  =  D₋ f x₀ - D₋ g x₀
          := rfl

theorem_info LeftDerivExprRule.sub {
  name := "Subtraction rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sub"]
}

#page theorem RightDerivExprRule.sub
  : D₊ (f - g) x₀ =. D₊ f x₀ - D₊ g x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_sub
    _  =  D₊ f x₀ - D₊ g x₀
          := rfl

theorem_info RightDerivExprRule.sub {
  name := "Subtraction rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sub"]
}

theorem Deriv.sub
  : Deriv F x₀ D₁ → Deriv G x₀ D₂ → Deriv (F - G) x₀ (D₁ - D₂)
:= sorry

theorem_info Deriv.sub {
  name := "Subtraction rule for derivative",
  tags := ["Deriv", "Sub"]
}

theorem LeftDeriv.sub
  : LeftDeriv F x₀ D₁ → LeftDeriv G x₀ D₂ → LeftDeriv (F - G) x₀ (D₁ - D₂)
:= sorry

theorem_info LeftDeriv.sub {
  name := "Subtraction rule for left derivative",
  tags := ["LeftDeriv", "Sub"]
}

theorem RightDeriv.sub
  : RightDeriv F x₀ D₁ → RightDeriv G x₀ D₂ → RightDeriv (F - G) x₀ (D₁ - D₂)
:= sorry

theorem_info RightDeriv.sub {
  name := "Subtraction rule for right derivative",
  tags := ["RightDeriv", "Sub"]
}

theorem DerivExprRule.mul
  : D (f * g) x₀ =? D f x₀ * the (g x₀) + D g x₀ * the (f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D f x₀ = the a
  | proof => proper_reflect
  calc
    _  =  lim x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_add
    _  =. the (g x₀) * lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_smul
    _  =. the (g x₀) * lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim x₀ f
          := by lim_mul
    _  =  D f x₀ * the (g x₀) + D g x₀ * the (f x₀)
          := by rw [DerivExpr.toCont h_Df]; ac_rfl

theorem_info DerivExprRule.mul {
  name := "Multiplication rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Mul"]
}

theorem LeftDerivExprRule.mul
  : D₋ (f * g) x₀ =? D₋ f x₀ * the (g x₀) + D₋ g x₀ * the (f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D₋ f x₀ = the a
  | proof => proper_reflect
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_add
    _  =. the (g x₀) * lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_smul
    _  =. the (g x₀) * lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim₋ x₀ f
          := by lim_mul
    _  =  D₋ f x₀ * the (g x₀) + D₋ g x₀ * the (f x₀)
          := by rw [LeftDerivExpr.toCont h_Df]; ac_rfl

theorem_info LeftDerivExprRule.mul {
  name := "Multiplication rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Mul"]
}

theorem RightDerivExprRule.mul
  : D₊ (f * g) x₀ =? D₊ f x₀ * the (g x₀) + D₊ g x₀ * the (f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D₊ f x₀ = the a
  | proof => proper_reflect
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_add
    _  =. the (g x₀) * lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by lim_smul
    _  =. the (g x₀) * lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim₊ x₀ f
          := by lim_mul
    _  =  D₊ f x₀ * the (g x₀) + D₊ g x₀ * the (f x₀)
          := by rw [RightDerivExpr.toCont h_Df]; ac_rfl

theorem_info RightDerivExprRule.mul {
  name := "Multiplication rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Mul"]
}

theorem Deriv.mul
  : Deriv F x₀ D₁ → Deriv G x₀ D₂
    → Deriv (F * G) x₀ (D₁ * G.map x₀ + F.map x₀ * D₂)
:= sorry

theorem_info Deriv.mul {
  name := "Multiplication rule for derivative",
  tags := ["Deriv", "Mul"]
}

theorem LeftDeriv.mul
  : LeftDeriv F x₀ D₁ → LeftDeriv G x₀ D₂
    → LeftDeriv (F * G) x₀ (D₁ * G.map x₀ + F.map x₀ * D₂)
:= sorry

theorem_info LeftDeriv.mul {
  name := "Multiplication rule for left derivative",
  tags := ["LeftDeriv", "Mul"]
}

theorem RightDeriv.mul
  : RightDeriv F x₀ D₁ → RightDeriv G x₀ D₂
    → RightDeriv (F * G) x₀ (D₁ * G.map x₀ + F.map x₀ * D₂)
:= sorry

theorem_info RightDeriv.mul {
  name := "Multiplication rule for right derivative",
  tags := ["RightDeriv", "Mul"]
}

theorem DerivExprRule.npow
  : D (f ^ n) x₀ =? the (n : ℝ) * D f x₀ * the (f x₀ ^ (n - 1))
:= script
  induction n
  | zero =>
    intro_proper
    claim hf_proper : ∃ a, D f x₀ = the a
    | proof => proper_reflect
    obtain_exist ⟨D₁, hD₁⟩ := hf_proper
    calc
      D (f ^ 0) x₀ =  D (fun _ ↦ 1) x₀
                      := rfl
      _            =  lim x₀ fun _ ↦ 0
                      := by lim_congr 1; grind
      _            =  the 0
                      := by lim_cont
      _            =. the ((0 : ℕ) : ℝ) * D f x₀ * the (f x₀ ^ (0 - 1))
                      := by rw [hD₁]; expr_simp; ring_nf; rfl
  | succ n ih =>
    intro_proper'
    claim hf_proper : ∃ a, D f x₀ =. the a
    | proof => proper_reflect
    obtain_exist ⟨D₁, hD₁⟩ := hf_proper
    calc
      _  =? D (f ^ n) x₀ * the (f x₀) + D f x₀ * the (f x₀ ^ n)
            := mul
      _  =? (the (n : ℝ) * D f x₀ * the (f x₀ ^ (n - 1))) * the (f x₀) +
            D f x₀ * the (f x₀ ^ n)
            := by
              intro h_step
              gcongr
              apply ih
              poly_rw [hD₁]
              trivial
      _  =  (the (n : ℝ) * the D₁ * the (f x₀ ^ (n - 1))) * the (f x₀) +
            the D₁ * the (f x₀ ^ n)
            := by poly_rw [hD₁]
      _  =  the (n : ℝ) * D f x₀ * the (f x₀ ^ (n + 1 - 1))
              + D f x₀ * the (f x₀ ^ (n + 1 - 1))
            := by
              poly_rw [hD₁]
              rw [Nat.add_sub_cancel]
              expr_simp
              by_cases hn : n = 0
              · subst n
                norm_num
              · have hn_pow : f x₀ ^ (n - 1) * f x₀ = f x₀ ^ n := by
                  nth_rewrite 2 [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
                  rw [pow_succ]
                rw [mul_assoc, hn_pow]
      _  =  the (n : ℝ) * D f x₀ * the (f x₀ ^ (n + 1 - 1))
              + the 1 * D f x₀ * the (f x₀ ^ (n + 1 - 1))
            := by poly_rw [hD₁]; expr_simp; grind
      _  =  the ((n + 1 : ℕ) : ℝ) * D f x₀ * the (f x₀ ^ (n + 1 - 1))
            := by
              poly_rw [hD₁]
              expr_simp
              congr 1
              push_cast
              ring

theorem_info DerivExprRule.npow {
  name := "Natural number power rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "NPow"]
}

theorem LeftDerivExprRule.npow
  : D₋ (f ^ n) x₀ =? the (n : ℝ) * D₋ f x₀ * the (f x₀ ^ (n - 1))
:= sorry

theorem_info LeftDerivExprRule.npow {
  name := "Natural number power rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "NPow"]
}

theorem RightDerivExprRule.npow
  : D₊ (f ^ n) x₀ =? the (n : ℝ) * D₊ f x₀ * the (f x₀ ^ (n - 1))
:= sorry

theorem_info RightDerivExprRule.npow {
  name := "Natural number power rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "NPow"]
}

theorem Deriv.npow
  : Deriv F x₀ D₁ → Deriv (F ^ n) x₀ (n * D₁ * F.map x₀ ^ (n - 1))
:= by
  intro h_F
  use_expr
  case expr =>
    change_to =.
    suffices h : D (F ^ n).map x₀ =? the (n * D₁ * F.map x₀ ^ (n - 1)) from h trivial
    calc
      D (F ^ n).map x₀ =? the (n : ℝ) * D F.map x₀ * the (F.map x₀ ^ (n - 1))
                          := DerivExprRule.npow
      _ =. the (n * D₁ * F.map x₀ ^ (n - 1)) := by
        rw [h_F.toDerivExpr]; expr_simp
  case side =>
    rcases h_F.1 with ⟨δ, h_δ, hdom⟩
    exact ⟨δ, h_δ, fun _ hx => (hdom hx).1.1.1⟩

theorem_info Deriv.npow {
  name := "Natural power rule for derivative",
  tags := ["Deriv", "NPow"]
}

theorem LeftDeriv.npow
  : LeftDeriv F x₀ D₁ → LeftDeriv (F ^ n) x₀ (n * D₁ * F.map x₀ ^ (n - 1))
:= sorry

theorem_info LeftDeriv.npow {
  name := "Natural power rule for left derivative",
  tags := ["LeftDeriv", "NPow"]
}

theorem RightDeriv.npow
  : RightDeriv F x₀ D₁ → RightDeriv (F ^ n) x₀ (n * D₁ * F.map x₀ ^ (n - 1))
:= sorry

theorem_info RightDeriv.npow {
  name := "Natural power rule for right derivative",
  tags := ["RightDeriv", "NPow"]
}

theorem DerivExprRule.inv
  : D f⁻¹ x₀ =? - D f x₀ / the (f x₀ ^ 2)
:= script
  intro_proper
  claim hf_proper : ∃ a, D f x₀ = the a
  | proof => proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ 0
  | proof => infer
    ∃ a, D f x₀ = the a  => lim x₀ f = the (f x₀)
                            := DerivExpr.toCont hf_proper
                         => FuncLimit ⟨f, Iii⟩ x₀ (f x₀)
                            := FuncLimit.fromFuncLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ 0
                            := FuncLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; func_apply; grind
    _  =. lim x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀))) / lim x₀ fun x ↦ f x * f x₀
          := by lim_div
    _  =. - lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim x₀ fun x ↦ f x * f x₀
          := by lim_neg
    _  =  - D f x₀ / lim x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D f x₀ / (the (f x₀) * lim x₀ f)
          := by lim_smul
    _  =  - D f x₀ / (the (f x₀) * the (f x₀))
          := by rw [DerivExpr.toCont hf_proper]
    _  =  - D f x₀ / the (f x₀ ^ 2)
          := by expr_simp; grind

theorem_info DerivExprRule.inv {
  name := "Reciprocal rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Inv"]
}

theorem LeftDerivExprRule.inv
  : D₋ f⁻¹ x₀ =? - D₋ f x₀ / the (f x₀ ^ 2)
:= script
  intro_proper
  claim hf_proper : ∃ a, D₋ f x₀ = the a
  | proof => proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) x₀, f x ≠ 0
  | proof => infer
    ∃ a, D₋ f x₀ = the a => lim₋ x₀ f = the (f x₀)
                            := LeftDerivExpr.toCont hf_proper
                         => LeftLimit ⟨f, Iii⟩ x₀ (f x₀)
                            := LeftLimit.fromLeftLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) x₀, f x ≠ 0
                            := LeftLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim₋ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; func_apply; grind
    _  =. lim₋ x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀)))
            / lim₋ x₀ fun x ↦ f x * f x₀
          := by lim_div
    _  =. - lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim₋ x₀ fun x ↦ f x * f x₀
          := by lim_neg
    _  =  - D₋ f x₀ / lim₋ x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D₋ f x₀ / (the (f x₀) * lim₋ x₀ f)
          := by lim_smul
    _  =  - D₋ f x₀ / (the (f x₀) * the (f x₀))
          := by rw [LeftDerivExpr.toCont hf_proper]
    _  =  - D₋ f x₀ / the (f x₀ ^ 2)
          := by expr_simp; grind

theorem_info LeftDerivExprRule.inv {
  name := "Reciprocal rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Inv"]
}

theorem RightDerivExprRule.inv
  : D₊ f⁻¹ x₀ =? - D₊ f x₀ / the (f x₀ ^ 2)
:= script
  intro_proper
  claim hf_proper : ∃ a, D₊ f x₀ = the a
  | proof => proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), f x ≠ 0
  | proof => infer
    ∃ a, D₊ f x₀ = the a => lim₊ x₀ f = the (f x₀)
                            := RightDerivExpr.toCont hf_proper
                         => RightLimit ⟨f, Iii⟩ x₀ (f x₀)
                            := RightLimit.fromRightLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), f x ≠ 0
                            := RightLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim₊ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; func_apply; grind
    _  =. lim₊ x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀)))
            / lim₊ x₀ fun x ↦ f x * f x₀
          := by lim_div
    _  =. - lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim₊ x₀ fun x ↦ f x * f x₀
          := by lim_neg
    _  =  - D₊ f x₀ / lim₊ x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D₊ f x₀ / (the (f x₀) * lim₊ x₀ f)
          := by lim_smul
    _  =  - D₊ f x₀ / (the (f x₀) * the (f x₀))
          := by rw [RightDerivExpr.toCont hf_proper]
    _  =  - D₊ f x₀ / the (f x₀ ^ 2)
          := by expr_simp; grind

theorem_info RightDerivExprRule.inv {
  name := "Reciprocal rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Inv"]
}

theorem Deriv.inv
    (h_F_ne0 : F.map x₀ ≠ 0)
  : Deriv F x₀ D₁ → Deriv F⁻¹ x₀ (-D₁ / F.map x₀ ^ 2)
:= by
  intro h_F
  use_expr
  case expr =>
    change_to =.
    suffices h : D F⁻¹.map x₀ =? the (-D₁ / F.map x₀ ^ 2) from h trivial
    calc
      D F⁻¹.map x₀ =? - D F.map x₀ / the (F.map x₀ ^ 2) := DerivExprRule.inv
      _ = the (-D₁ / F.map x₀ ^ 2) := by rw [h_F.toDerivExpr]; expr_simp
  case side =>
    have h_cont : FuncLimit F x₀ (F.map x₀) := by
      apply FuncLimit.fromFuncLimitExpr
      · rcases h_F.1 with ⟨δ, h_δ, hdom⟩
        exact ⟨δ, h_δ, fun _ hx => (hdom hx).1.1.1⟩
      · exact DerivExpr.toCont ⟨D₁, h_F.toDerivExpr⟩
    exact (FuncLimit.Inv h_F_ne0 h_cont).1

theorem_info Deriv.inv {
  name := "Reciprocal rule for derivative",
  tags := ["Deriv", "Inv"]
}

theorem LeftDeriv.inv
    (h_F_ne0 : F.map x₀ ≠ 0)
  : LeftDeriv F x₀ D₁ → LeftDeriv F⁻¹ x₀ (-D₁ / F.map x₀ ^ 2)
:= sorry

theorem_info LeftDeriv.inv {
  name := "Reciprocal rule for left derivative",
  tags := ["LeftDeriv", "Inv"]
}

theorem RightDeriv.inv
    (h_F_ne0 : F.map x₀ ≠ 0)
  : RightDeriv F x₀ D₁ → RightDeriv F⁻¹ x₀ (-D₁ / F.map x₀ ^ 2)
:= sorry

theorem_info RightDeriv.inv {
  name := "Reciprocal rule for right derivative",
  tags := ["RightDeriv", "Inv"]
}

theorem DerivExprRule.div
  : D (f / g) x₀ =? (D f x₀ * the (g x₀) - D g x₀ * the (f x₀)) / the (g x₀ ^ 2)
:= script
  intro_proper'
  claim hf_proper : ∃ a, D f x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D g x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  | proof => proper_reflect
  calc
    _  =  D (f * g⁻¹) x₀
          := rfl
    _  =? D f x₀ * the ((g⁻¹) x₀) + D g⁻¹ x₀ * the (f x₀)
          := mul
    _  =? D f x₀ * the ((g⁻¹) x₀) + (- D g x₀ / the (g x₀ ^ 2)) * the (f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / the (g x₀ ^ 2) : LimitValue).isProper
            expr_simp
            trivial
    _  =  D f x₀ * the ((g⁻¹) x₀) + (- the Dg / the (g x₀ ^ 2)) * the (f x₀)
          := by poly_rw [hDg]
    _  =  D f x₀ * the ((g⁻¹) x₀) + (the (-Dg) / the (g x₀ ^ 2)) * the (f x₀)
          := rfl
    _  =  D f x₀ * the ((g⁻¹) x₀) + the (-Dg / g x₀ ^ 2) * the (f x₀)
          := by expr_simp
    _  =  (D f x₀ * the (g x₀) - D g x₀ * the (f x₀)) / the (g x₀ ^ 2)
          := by
            func_apply
            poly_rw [hDf, hDg]
            expr_simp
            grind

theorem_info DerivExprRule.div {
  name := "Division rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Div"]
}

theorem LeftDerivExprRule.div
  : D₋ (f / g) x₀ =? (D₋ f x₀ * the (g x₀) - D₋ g x₀ * the (f x₀)) / the (g x₀ ^ 2)
:= script
  intro_proper'
  claim hf_proper : ∃ a, D₋ f x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D₋ g x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  | proof => proper_reflect
  calc
    _  =  D₋ (f * g⁻¹) x₀
          := rfl
    _  =? D₋ f x₀ * the ((g⁻¹) x₀) + D₋ g⁻¹ x₀ * the (f x₀)
          := mul
    _  =? D₋ f x₀ * the ((g⁻¹) x₀) + (- D₋ g x₀ / the (g x₀ ^ 2)) * the (f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / the (g x₀ ^ 2) : LimitValue).isProper
            expr_simp
            trivial
    _  =  D₋ f x₀ * the ((g⁻¹) x₀) + (- the Dg / the (g x₀ ^ 2)) * the (f x₀)
          := by poly_rw [hDg]
    _  =  D₋ f x₀ * the ((g⁻¹) x₀) + (the (-Dg) / the (g x₀ ^ 2)) * the (f x₀)
          := rfl
    _  =  D₋ f x₀ * the ((g⁻¹) x₀) + the (-Dg / g x₀ ^ 2) * the (f x₀)
          := by expr_simp
    _  =  (D₋ f x₀ * the (g x₀) - D₋ g x₀ * the (f x₀)) / the (g x₀ ^ 2)
          := by func_apply; poly_rw [hDf, hDg]; expr_simp; grind

theorem_info LeftDerivExprRule.div {
  name := "Division rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Div"]
}

theorem RightDerivExprRule.div
  : D₊ (f / g) x₀ =? (D₊ f x₀ * the (g x₀) - D₊ g x₀ * the (f x₀)) / the (g x₀ ^ 2)
:= script
  intro_proper'
  claim hf_proper : ∃ a, D₊ f x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D₊ g x₀ =. the a
  | proof => proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  | proof => proper_reflect
  calc
    _  =  D₊ (f * g⁻¹) x₀
          := rfl
    _  =? D₊ f x₀ * the ((g⁻¹) x₀) + D₊ g⁻¹ x₀ * the (f x₀)
          := mul
    _  =? D₊ f x₀ * the ((g⁻¹) x₀) + (- D₊ g x₀ / the (g x₀ ^ 2)) * the (f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / the (g x₀ ^ 2) : LimitValue).isProper
            expr_simp
            trivial
    _  =  D₊ f x₀ * the ((g⁻¹) x₀) + (- the Dg / the (g x₀ ^ 2)) * the (f x₀)
          := by poly_rw [hDg]
    _  =  D₊ f x₀ * the ((g⁻¹) x₀) + (the (-Dg) / the (g x₀ ^ 2)) * the (f x₀)
          := rfl
    _  =  D₊ f x₀ * the ((g⁻¹) x₀) + the (-Dg / g x₀ ^ 2) * the (f x₀)
          := by expr_simp
    _  =  (D₊ f x₀ * the (g x₀) - D₊ g x₀ * the (f x₀)) / the (g x₀ ^ 2)
          := by func_apply; poly_rw [hDf, hDg]; expr_simp; grind

theorem_info RightDerivExprRule.div {
  name := "Division rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Div"]
}

theorem Deriv.div
    (h_G_ne0 : G.map x₀ ≠ 0)
  : Deriv F x₀ D₁ → Deriv G x₀ D₂
    → Deriv (F / G) x₀ ((D₁ * G.map x₀ - F.map x₀ * D₂) / (G.map x₀) ^ 2)
:= by
  intro h_F h_G
  use_expr
  case expr =>
    change_to =.
    suffices h : D (F / G).map x₀ =?
        the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) from h trivial
    calc
      D (F / G).map x₀ =? (D F.map x₀ * the (G.map x₀) -
          D G.map x₀ * the (F.map x₀)) / the (G.map x₀ ^ 2) := DerivExprRule.div
      _ = the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) := by
        rw [h_F.toDerivExpr, h_G.toDerivExpr]
        expr_simp; grind
  case side =>
    rcases (h_F.mul (h_G.inv h_G_ne0)).1 with ⟨δ, h_δ, hdom⟩
    refine ⟨δ, h_δ, ?_⟩
    intro x hx
    have h := (hdom hx).1.1.1
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem_info Deriv.div {
  name := "Division rule for derivative",
  tags := ["Deriv", "Div"]
}

theorem LeftDeriv.div
    (h_G_ne0 : G.map x₀ ≠ 0)
  : LeftDeriv F x₀ D₁ → LeftDeriv G x₀ D₂
    → LeftDeriv (F / G) x₀ ((D₁ * G.map x₀ - F.map x₀ * D₂) / (G.map x₀) ^ 2)
:= by
  intro h_F h_G
  use_expr
  case expr =>
    change_to =.
    suffices h : D₋ (F / G).map x₀ =?
        the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) from h trivial
    calc
      D₋ (F / G).map x₀ =? (D₋ F.map x₀ * the (G.map x₀) -
          D₋ G.map x₀ * the (F.map x₀)) / the (G.map x₀ ^ 2) := LeftDerivExprRule.div
      _ = the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) := by
        rw [h_F.toLeftDerivExpr, h_G.toLeftDerivExpr]
        expr_simp; grind
  case side =>
    rcases (h_F.mul (h_G.inv h_G_ne0)).1 with ⟨δ, h_δ, hdom⟩
    refine ⟨δ, h_δ, ?_⟩
    intro x hx
    have h := (hdom hx).1.1.1
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem_info LeftDeriv.div {
  name := "Division rule for left derivative",
  tags := ["LeftDeriv", "Div"]
}

theorem RightDeriv.div
    (h_G_ne0 : G.map x₀ ≠ 0)
  : RightDeriv F x₀ D₁ → RightDeriv G x₀ D₂
    → RightDeriv (F / G) x₀ ((D₁ * G.map x₀ - F.map x₀ * D₂) / (G.map x₀) ^ 2)
:= by
  intro h_F h_G
  use_expr
  case expr =>
    change_to =.
    suffices h : D₊ (F / G).map x₀ =?
        the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) from h trivial
    calc
      D₊ (F / G).map x₀ =? (D₊ F.map x₀ * the (G.map x₀) -
          D₊ G.map x₀ * the (F.map x₀)) / the (G.map x₀ ^ 2) := RightDerivExprRule.div
      _ = the ((D₁ * G.map x₀ - F.map x₀ * D₂) / G.map x₀ ^ 2) := by
        rw [h_F.toRightDerivExpr, h_G.toRightDerivExpr]
        expr_simp; grind
  case side =>
    rcases (h_F.mul (h_G.inv h_G_ne0)).1 with ⟨δ, h_δ, hdom⟩
    refine ⟨δ, h_δ, ?_⟩
    intro x hx
    have h := (hdom hx).1.1.1
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem_info RightDeriv.div {
  name := "Division rule for right derivative",
  tags := ["RightDeriv", "Div"]
}

theorem DerivExprRule.comp
  : D (f ∘ g) x₀ =? D f (g x₀) * D g x₀
:= by
  script_intro_proper
  script_claim hf_proper : ∃ a, D f (g x₀) =. the a
  case proof => proper_reflect
  script_claim hg_proper : ∃ a, D g x₀ = the a
  case proof => proper_reflect
  script_obtain_exist ⟨D₁, hD₁⟩ := hf_proper
  let slope (u : ℝ) : ℝ :=
    if u = g x₀ then D₁
    else (f u - f (g x₀)) / (u - g x₀)
  calc
    _  =  lim x₀ fun x ↦ slope (g x) * ((g x - g x₀) / (x - x₀))
          := by
            lim_congr 1
            rename_i x _
            by_cases g x = g x₀
            · grind
            · unfold slope; grind
    _  =. lim x₀ (slope ∘ g) * lim x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by lim_mul
    _  =  D f (g x₀) * D g x₀
          := by
            have h_slope_lim : lim (g x₀) slope =. the (slope (g x₀)) := by
              simp only [slope]
              calc
                _ = lim (g x₀) fun u ↦ (f u - f (g x₀)) / (u - g x₀)
                    := by lim_congr' 1; grind
                _ =. the D₁
                    := hD₁
            rw [show lim x₀ (slope ∘ g) = the D₁ from by
              change_to =.
              apply PolyCalc.pe_of_eip (by trivial)
              calc
                _ =? lim? (lim x₀ g) slope := by
                  lim_subst using (by rw [DerivExpr.toCont hg_proper]), h_slope_lim
                _ = lim (g x₀) slope := by
                  rw [DerivExpr.toCont hg_proper]; rfl
                _ =. the D₁ := by simpa [slope] using h_slope_lim, PolyCalc.eq_of_pe trivial hD₁]
            rfl

theorem_info DerivExprRule.comp {
  name := "Chain rule for derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Comp"]
}

theorem LeftDerivExprRule.comp
  : D₋ (f ∘ g) x₀ =? D f (g x₀) * D₋ g x₀
:= sorry

theorem_info LeftDerivExprRule.comp {
  name := "Chain rule for left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Comp"]
}

theorem RightDerivExprRule.comp
  : D₊ (f ∘ g) x₀ =? D f (g x₀) * D₊ g x₀
:= sorry

theorem_info RightDerivExprRule.comp {
  name := "Chain rule for right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Comp"]
}

theorem Deriv.comp
    (h_dom : G.map x₀ ∈ F.domain)
  : Deriv F (G.map x₀) D₁ → Deriv G x₀ D₂ → Deriv (F ⊙ G) x₀ (D₁ * D₂)
:= sorry

theorem_info Deriv.comp {
  name := "Chain rule for derivative",
  tags := ["Deriv", "Comp"]
}

theorem LeftDeriv.comp
    (h_dom : G.map x₀ ∈ F.domain)
  : Deriv F (G.map x₀) D₁ → LeftDeriv G x₀ D₂
    → LeftDeriv (F ⊙ G) x₀ (D₁ * D₂)
:= sorry

theorem_info LeftDeriv.comp {
  name := "Chain rule for left derivative",
  tags := ["LeftDeriv", "Comp"]
}

theorem RightDeriv.comp
    (h_dom : G.map x₀ ∈ F.domain)
  : Deriv F (G.map x₀) D₁ → RightDeriv G x₀ D₂
    → RightDeriv (F ⊙ G) x₀ (D₁ * D₂)
:= sorry

theorem_info RightDeriv.comp {
  name := "Chain rule for right derivative",
  tags := ["RightDeriv", "Comp"]
}

end



-/
