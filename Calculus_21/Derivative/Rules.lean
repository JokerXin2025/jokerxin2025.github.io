/-
    «Calculus_21».Derivative.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs
import «Calculus_21».Limit.Continuity.Elementary
import «Calculus_21».Limit.Tactics.Congr
import «Calculus_21».Limit.Tactics.Subst


/-! # Derivative Calculation Rules -/

namespace Calculus_21
open RFunction (diff)
variable {k x₀ : ℝ} {f g : RFunction}

theorem DerivExprRule.smul
  : ∀ x, ↑(diff ((k : ℝ') • f) x) =. the k * D f x
:= script
  intro x₀
  calc
    D ((k : ℝ') • f) x₀
       =  lim x₀ fun x ↦ (↑k * f x - ↑k * f x₀) / (↑x - ↑x₀)
          := rfl
    _  =  lim x₀ fun x ↦ ↑k * ((f x - f x₀) / (↑x - ↑x₀))
          := by lim_congr 1; sorry -- grind
    _  =. the k * lim x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D f x₀
          := rfl

theorem_info DerivExprRule.smul {
  -- name := "Left scalar multiplication rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "SMul"]
}

#page theorem DerivExprRule.smul'
  : D (f · * (k : ℝ')) =. (the k : LimitValue) • D f
:= script
  calc
    _  =  D ((k : ℝ') • f) x₀
          := by lim_congr 1; sorry -- func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D f x₀
          := smul

theorem_info DerivExprRule.smul' {
  -- name := "Right scalar multiplication rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "SMul"]
}

#page theorem LeftDerivExprRule.smul
  : D₋ ((k : ℝ') • f) x₀ =. the k * D₋ f x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ (k * f x - k * f x₀) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ k * ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; sorry -- grind
    _  =. the k * lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D₋ f x₀
          := rfl

theorem_info LeftDerivExprRule.smul {
  -- name := "Left scalar multiplication rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "SMul"]
}

#page theorem LeftDerivExprRule.smul'
  : D₋ (f · * (k : ℝ')) x₀ =. the k * D₋ f x₀
:= script
  calc
    _  =  D₋ ((k : ℝ') • f) x₀
          := by lim_congr 1; sorry -- func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D₋ f x₀
          := smul

theorem_info LeftDerivExprRule.smul' {
  -- name := "Right scalar multiplication rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "SMul"]
}

#page theorem RightDerivExprRule.smul
  : D₊ ((k : ℝ') • f) x₀ =. the k * D₊ f x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ (k * f x - k * f x₀) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ k * ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; sorry -- grind
    _  =. the k * lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by lim_smul
    _  =  the k * D₊ f x₀
          := rfl

theorem_info RightDerivExprRule.smul {
  -- name := "Left scalar multiplication rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "SMul"]
}

#page theorem RightDerivExprRule.smul'
  : D₊ (f · * (k : ℝ')) x₀ =. the k * D₊ f x₀
:= script
  calc
    _  =  D₊ ((k : ℝ') • f) x₀
          := by lim_congr 1; sorry -- func_apply; simp only [smul_eq_mul]; grind
    _  =. the k * D₊ f x₀
          := smul

theorem_info RightDerivExprRule.smul' {
  -- name := "Right scalar multiplication rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "SMul"]
}

#page theorem DerivExprRule.add
  : D (f + g) x₀ =. D f x₀ + D g x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_add
    _  =  D f x₀ + D g x₀
          := rfl

theorem_info DerivExprRule.add {
  -- name := "Addition rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Add"]
}

#page theorem LeftDerivExprRule.add
  : D₋ (f + g) x₀ =. D₋ f x₀ + D₋ g x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_add
    _  =  D₋ f x₀ + D₋ g x₀
          := rfl

theorem_info LeftDerivExprRule.add {
  -- name := "Addition rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Add"]
}

#page theorem RightDerivExprRule.add
  : D₊ (f + g) x₀ =. D₊ f x₀ + D₊ g x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x + g x) - (f x₀ + g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀) + (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_add
    _  =  D₊ f x₀ + D₊ g x₀
          := rfl

theorem_info RightDerivExprRule.add {
  -- name := "Addition rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Add"]
}

#page theorem DerivExprRule.neg
  : D (-f) x₀ =. - D f x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; sorry -- grind
    _  =. - lim x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by sorry -- lim_neg
    _  =  - D f x₀
          := rfl

theorem_info DerivExprRule.neg {
  -- name := "Negation rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Neg"]
}

#page theorem LeftDerivExprRule.neg
  : D₋ (-f) x₀ =. - D₋ f x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; sorry -- grind
    _  =. - lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by sorry -- lim_neg
    _  =  - D₋ f x₀
          := rfl

theorem_info LeftDerivExprRule.neg {
  -- name := "Negation rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Neg"]
}

#page theorem RightDerivExprRule.neg
  : D₊ (-f) x₀ =. - D₊ f x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ (- f x - (- f x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀))
          := by lim_congr 1; sorry -- grind
    _  =. - lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀)
          := by sorry -- lim_neg
    _  =  - D₊ f x₀
          := rfl

theorem_info RightDerivExprRule.neg {
  -- name := "Negation rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Neg"]
}

#page theorem DerivExprRule.sub
  : D (f - g) x₀ =. D f x₀ - D g x₀
:= script
  calc
    _  =  lim x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_sub
    _  =  D f x₀ - D g x₀
          := rfl

theorem_info DerivExprRule.sub {
  -- name := "Subtraction rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Sub"]
}

#page theorem LeftDerivExprRule.sub
  : D₋ (f - g) x₀ =. D₋ f x₀ - D₋ g x₀
:= script
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_sub
    _  =  D₋ f x₀ - D₋ g x₀
          := rfl

theorem_info LeftDerivExprRule.sub {
  -- name := "Subtraction rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Sub"]
}

#page theorem RightDerivExprRule.sub
  : D₊ (f - g) x₀ =. D₊ f x₀ - D₊ g x₀
:= script
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x - g x) - (f x₀ - g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀) - (g x - g x₀) / (x - x₀)
          := by lim_congr 1; sorry -- grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            - lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀)
          := by sorry -- lim_sub
    _  =  D₊ f x₀ - D₊ g x₀
          := rfl

theorem_info RightDerivExprRule.sub {
  -- name := "Subtraction rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Sub"]
}

#page theorem DerivExprRule.mul
  : D (f * g) x₀ =? D f x₀ * ↑(g x₀) + D g x₀ * ↑(f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D f x₀ = the a
  | proof => admit "" -- proper_reflect
  calc
    _  =  lim x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; sorry -- grind
    _  =. lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_add
    _  =. ↑(g x₀) * lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_smul
    _  =. ↑(g x₀) * lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim x₀ f
          := by sorry -- lim_mul
    _  =  D f x₀ * ↑(g x₀) + D g x₀ * ↑(f x₀)
          := by rw [DerivExpr.toCont h_Df]; ac_rfl

theorem_info DerivExprRule.mul {
  -- name := "Multiplication rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Mul"]
}

#page theorem LeftDerivExprRule.mul
  : D₋ (f * g) x₀ =? D₋ f x₀ * ↑(g x₀) + D₋ g x₀ * ↑(f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D₋ f x₀ = the a
  | proof => admit "" -- proper_reflect
  calc
    _  =  lim₋ x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim₋ x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; sorry -- grind
    _  =. lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_add
    _  =. ↑(g x₀) * lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_smul
    _  =. ↑(g x₀) * lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₋ x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim₋ x₀ f
          := by sorry -- lim_mul
    _  =  D₋ f x₀ * ↑(g x₀) + D₋ g x₀ * ↑(f x₀)
          := by rw [LeftDerivExpr.toCont h_Df]; ac_rfl

theorem_info LeftDerivExprRule.mul {
  -- name := "Multiplication rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Mul"]
}

#page theorem RightDerivExprRule.mul
  : D₊ (f * g) x₀ =? D₊ f x₀ * ↑(g x₀) + D₊ g x₀ * ↑(f x₀)
:= script
  intro_proper
  claim h_Df : ∃ a, D₊ f x₀ = the a
  | proof => admit "" -- proper_reflect
  calc
    _  =  lim₊ x₀ fun x ↦ ((f x * g x) - (f x₀ * g x₀)) / (x - x₀)
          := rfl
    _  =  lim₊ x₀ fun x ↦
            (f x - f x₀) / (x - x₀) * g x₀ + (g x - g x₀) / (x - x₀) * f x
          := by lim_congr 1; sorry -- grind
    _  =. lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀) * g x₀)
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_add
    _  =. ↑(g x₀) * lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ fun x ↦ (g x - g x₀) / (x - x₀) * f x
          := by sorry -- lim_smul
    _  =. ↑(g x₀) * lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))
            + lim₊ x₀ (fun x ↦ (g x - g x₀) / (x - x₀)) * lim₊ x₀ f
          := by sorry -- lim_mul
    _  =  D₊ f x₀ * ↑(g x₀) + D₊ g x₀ * ↑(f x₀)
          := by rw [RightDerivExpr.toCont h_Df]; ac_rfl

theorem_info RightDerivExprRule.mul {
  -- name := "Multiplication rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Mul"]
}

/-
theorem DerivExprRule.npow {n : ℕ}
  : D (f ^ ↑ₙ n) x₀ =? the ↑n * D f x₀ * ↑(f x₀ ^ ↑ₙ(n - 1))
:= script
  induction n
  | zero =>
    intro_proper
    claim hf_proper : ∃ a, D f x₀ = the a
    | proof => admit "" -- proper_reflect
    obtain_exist ⟨D₁, hD₁⟩ := hf_proper
    calc
      D (f ^ (0 : ℝ')) x₀ =  D (fun _ ↦ 1) x₀
                      := by sorry -- grind
      _            =  lim x₀ fun _ ↦ 0
                      := by lim_congr 1; sorry -- grind
      _            =  the 0
                      := by lim_cont
      _            =. the ((0 : ℕ) : ℝ) * D f x₀ * ↑(f x₀ ^ ↑ₙ(0 - 1))
                      := by rw [hD₁]; expr_simp; ring_nf; sorry -- rfl
  | succ n ih =>
    intro_proper'
    claim hf_proper : ∃ a, D f x₀ =. the a
    | proof => admit "" -- proper_reflect
    obtain_exist ⟨D₁, hD₁⟩ := hf_proper
    calc
      _  =? D (f ^ ↑ₙ n) x₀ * ↑(f x₀) + D f x₀ * ↑(f x₀ ^ ↑ₙ n)
            := mul
      _  =? (the (n : ℝ) * D f x₀ * ↑(f x₀ ^ ↑ₙ(n - 1))) * ↑(f x₀) + D f x₀ * ↑(f x₀ ^ ↑ₙ n)
            := sorry /-by
              intro h_step
              gcongr
              apply ih
              poly_rw [hD₁]
              trivial-/
      _  =  (the (n : ℝ) * the D₁ * ↑(f x₀ ^ ↑ₙ(n - 1))) * ↑(f x₀) +
            the D₁ * ↑(f x₀ ^ ↑ₙ n)
            := by poly_rw [hD₁]
      _  =  the (n : ℝ) * D f x₀ * ↑(f x₀ ^ ↑ₙ(n + 1 - 1))
              + D f x₀ * ↑(f x₀ ^ ↑ₙ(n + 1 - 1))
            := by
              poly_rw [hD₁]
              rw [Nat.add_sub_cancel]
              expr_simp
              sorry /-by_cases hn : n = 0
              · subst n
                norm_num
              · have hn_pow : f x₀ ^ ↑ₙ(n - 1) * f x₀ = f x₀ ^ n := by
                  nth_rewrite 2 [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
                  rw [pow_succ]
                rw [mul_assoc, hn_pow]-/
      _  =  the (n : ℝ) * D f x₀ * ↑(f x₀ ^ ↑ₙ(n + 1 - 1))
              + the 1 * D f x₀ * ↑(f x₀ ^ ↑ₙ(n + 1 - 1))
            := by poly_rw [hD₁]; expr_simp; grind
      _  =  the ((n + 1 : ℕ) : ℝ) * D f x₀ * ↑(f x₀ ^ ↑ₙ(n + 1 - 1))
            := by
              poly_rw [hD₁]
              expr_simp
              congr 1
              push_cast
              ring; sorry

theorem_info DerivExprRule.npow {
  -- name := "Natural number power rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "NPow"]
}
-/

theorem LeftDerivExprRule.npow {n : ℕ}
  : D₋ (f ^ ((n : ℝ) : ℝ')) x₀ =? the ↑n * D₋ f x₀ * ↑(f x₀ ^ ((↑(n - 1) : ℝ) : ℝ'))
:= sorry

theorem_info LeftDerivExprRule.npow {
  -- name := "Natural number power rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "NPow"]
}

theorem RightDerivExprRule.npow {n : ℕ}
  : D₊ (f ^ ((n : ℝ) : ℝ')) x₀ =? the ↑n * D₊ f x₀ * ↑(f x₀ ^ ((↑(n - 1) : ℝ) : ℝ'))
:= sorry

theorem_info RightDerivExprRule.npow {
  -- name := "Natural number power rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "NPow"]
}

#page theorem DerivExprRule.inv
  : D f⁻¹ x₀ =? - D f x₀ / ↑(f x₀ ^ (2 : ℝ'))
:= script
  intro_proper
  claim hf_proper : ∃ a, D f x₀ = the a
  | proof => admit "" -- proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => admit "" -- proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ 0
  | proof => admit "" /-infer
    ∃ a, D f x₀ = the a  => lim x₀ f = ↑(f x₀)
                            := DerivExpr.toCont hf_proper
                         => FuncLimit f x₀ (f x₀)
                            := FuncLimit.fromFuncLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ 0
                            := FuncLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0-/
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; sorry -- func_apply; grind
    _  =. lim x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀))) / lim x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_div
    _  =. - lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_neg
    _  =  - D f x₀ / lim x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D f x₀ / (↑(f x₀) * lim x₀ f)
          := by sorry -- lim_smul
    _  =  - D f x₀ / (↑(f x₀) * ↑(f x₀))
          := by rw [DerivExpr.toCont hf_proper]
    _  =  - D f x₀ / ↑(f x₀ ^ (2 : ℝ'))
          := by sorry -- expr_simp; grind

theorem_info DerivExprRule.inv {
  -- name := "Reciprocal rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Inv"]
}

#page theorem LeftDerivExprRule.inv
  : D₋ f⁻¹ x₀ =? - D₋ f x₀ / ↑(f x₀ ^ (2 : ℝ'))
:= script
  intro_proper
  claim hf_proper : ∃ a, D₋ f x₀ = the a
  | proof => admit "" -- proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => admit "" -- proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) x₀, f x ≠ 0
  | proof => admit "" /-infer
    ∃ a, D₋ f x₀ = the a => lim₋ x₀ f = ↑(f x₀)
                            := LeftDerivExpr.toCont hf_proper
                         => LeftLimit ⟨f, Iii⟩ x₀ (f x₀)
                            := LeftLimit.fromLeftLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) x₀, f x ≠ 0
                            := LeftLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0-/
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim₋ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; sorry -- func_apply; grind
    _  =. lim₋ x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀)))
            / lim₋ x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_div
    _  =. - lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim₋ x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_neg
    _  =  - D₋ f x₀ / lim₋ x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D₋ f x₀ / (↑(f x₀) * lim₋ x₀ f)
          := by sorry -- lim_smul
    _  =  - D₋ f x₀ / (↑(f x₀) * ↑(f x₀))
          := by rw [LeftDerivExpr.toCont hf_proper]
    _  =  - D₋ f x₀ / ↑(f x₀ ^ (2 : ℝ'))
          := by sorry -- expr_simp; grind

theorem_info LeftDerivExprRule.inv {
  -- name := "Reciprocal rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Inv"]
}

#page theorem RightDerivExprRule.inv
  : D₊ f⁻¹ x₀ =? - D₊ f x₀ / ↑(f x₀ ^ (2 : ℝ'))
:= script
  intro_proper
  claim hf_proper : ∃ a, D₊ f x₀ = the a
  | proof => admit "" -- proper_reflect
  claim hf0 : f x₀ ≠ 0
  | proof => admit "" -- proper_reflect
  claim h_f_ne0 : ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), f x ≠ 0
  | proof => admit "" /-infer
    ∃ a, D₊ f x₀ = the a => lim₊ x₀ f = ↑(f x₀)
                            := RightDerivExpr.toCont hf_proper
                         => RightLimit ⟨f, Iii⟩ x₀ (f x₀)
                            := RightLimit.fromRightLimitExpr ⟨1, zero_lt_one, subset_univ _⟩ ?_
                         => ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), f x ≠ 0
                            := RightLimit.LocallyNeZero (F := ⟨f, Iii⟩) ?_ hf0-/
  obtain_exist ⟨δ, h_δ, hf_ne⟩ := h_f_ne0
  calc
    _  =  lim₊ x₀ fun x ↦ - ((f x - f x₀) / (x - x₀)) / (f x * f x₀)
          := by lim_congr δ; sorry -- func_apply; grind
    _  =. lim₊ x₀ (fun x ↦ - ((f x - f x₀) / (x - x₀)))
            / lim₊ x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_div
    _  =. - lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀)) / lim₊ x₀ fun x ↦ f x * f x₀
          := by sorry -- lim_neg
    _  =  - D₊ f x₀ / lim₊ x₀ fun x ↦ f x * f x₀
          := rfl
    _  =. - D₊ f x₀ / (↑(f x₀) * lim₊ x₀ f)
          := by sorry -- lim_smul
    _  =  - D₊ f x₀ / (↑(f x₀) * ↑(f x₀))
          := by rw [RightDerivExpr.toCont hf_proper]
    _  =  - D₊ f x₀ / ↑(f x₀ ^ (2 : ℝ'))
          := by sorry -- expr_simp; grind

theorem_info RightDerivExprRule.inv {
  -- name := "Reciprocal rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Inv"]
}

/-
theorem DerivExprRule.div
  : D (f / g) x₀ =? (D f x₀ * ↑(g x₀) - D g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
:= script
  intro_proper'
  claim hf_proper : ∃ a, D f x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D g x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  -- claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  -- | proof => admit "" -- proper_reflect
  calc
    _  =  D (f * g⁻¹) x₀
          := rfl
    _  =? D f x₀ * ↑((g⁻¹) x₀) + D g⁻¹ x₀ * ↑(f x₀)
          := mul
    _  =? D f x₀ * ↑((g⁻¹) x₀) + (- D g x₀ / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / ↑(g x₀ ^ 2) : LimitValue).isProper
            expr_simp
            trivial
    _  =  D f x₀ * ↑((g⁻¹) x₀) + (- the Dg / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by poly_rw [hDg]
    _  =  D f x₀ * ↑((g⁻¹) x₀) + (the (-Dg) / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := rfl
    _  =  D f x₀ * ↑((g⁻¹) x₀) + ↑(-Dg / g x₀ ^ (2 : ℝ')) * ↑(f x₀)
          := by expr_simp
    _  =  (D f x₀ * ↑(g x₀) - D g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
          := sorry /-by
            func_apply
            poly_rw [hDf, hDg]
            expr_simp
            grind-/

theorem_info DerivExprRule.div {
  -- name := "Division rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Div"]
}

theorem LeftDerivExprRule.div
  : D₋ (f / g) x₀ =? (D₋ f x₀ * ↑(g x₀) - D₋ g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
:= script
  intro_proper'
  claim hf_proper : ∃ a, D₋ f x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D₋ g x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  -- claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  -- | proof => admit "" -- proper_reflect
  calc
    _  =  D₋ (f * g⁻¹) x₀
          := rfl
    _  =? D₋ f x₀ * ↑((g⁻¹) x₀) + D₋ g⁻¹ x₀ * ↑(f x₀)
          := mul
    _  =? D₋ f x₀ * ↑((g⁻¹) x₀) + (- D₋ g x₀ / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / ↑(g x₀ ^ (2 : ℝ'))).isProper
            expr_simp
            trivial
    _  =  D₋ f x₀ * ↑((g⁻¹) x₀) + (- the Dg / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by poly_rw [hDg]
    _  =  D₋ f x₀ * ↑((g⁻¹) x₀) + (the (-Dg) / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := rfl
    _  =  D₋ f x₀ * ↑((g⁻¹) x₀) + ↑(-Dg / g x₀ ^ (2 : ℝ')) * ↑(f x₀)
          := by expr_simp
    _  =  (D₋ f x₀ * ↑(g x₀) - D₋ g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
          := by sorry -- func_apply; poly_rw [hDf, hDg]; expr_simp; grind

theorem_info LeftDerivExprRule.div {
  -- name := "Division rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Div"]
}

theorem RightDerivExprRule.div
  : D₊ (f / g) x₀ =? (D₊ f x₀ * ↑(g x₀) - D₊ g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
:= script
  intro_proper'
  claim hf_proper : ∃ a, D₊ f x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Df, hDf⟩ := hf_proper
  claim hg_proper : ∃ a, D₊ g x₀ =. the a
  | proof => admit "" -- proper_reflect
  obtain_exist ⟨Dg, hDg⟩ := hg_proper
  -- claim h_den_ne0 : g x₀ ^ 2 ≠ 0
  -- | proof => admit "" -- proper_reflect
  calc
    _  =  D₊ (f * g⁻¹) x₀
          := rfl
    _  =? D₊ f x₀ * ↑((g⁻¹) x₀) + D₊ g⁻¹ x₀ * ↑(f x₀)
          := mul
    _  =? D₊ f x₀ * ↑((g⁻¹) x₀) + (- D₊ g x₀ / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by
            intro _
            gcongr
            apply inv
            poly_rw [hDg]
            change (the (-Dg) / ↑(g x₀ ^ (2 : ℝ'))).isProper
            expr_simp
            trivial
    _  =  D₊ f x₀ * ↑((g⁻¹) x₀) + (- the Dg / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := by poly_rw [hDg]
    _  =  D₊ f x₀ * ↑((g⁻¹) x₀) + (the (-Dg) / ↑(g x₀ ^ (2 : ℝ'))) * ↑(f x₀)
          := rfl
    _  =  D₊ f x₀ * ↑((g⁻¹) x₀) + ↑(-Dg / g x₀ ^ (2 : ℝ')) * ↑(f x₀)
          := by expr_simp
    _  =  (D₊ f x₀ * ↑(g x₀) - D₊ g x₀ * ↑(f x₀)) / ↑(g x₀ ^ (2 : ℝ'))
          := by sorry -- func_apply; poly_rw [hDf, hDg]; expr_simp; grind

theorem_info RightDerivExprRule.div {
  -- name := "Division rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Div"]
}
-/

/-
theorem DerivExprRule.comp
  : D (f ↑∘ g) x₀ =? D f (g x₀) * D g x₀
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
  -- name := "Chain rule for derivative",
  -- tags := ["_ExprRule_", "DerivExpr", "Comp"]
}

theorem LeftDerivExprRule.comp
  : D₋ (f ↑∘ g) x₀ =? D f (g x₀) * D₋ g x₀
:= sorry

theorem_info LeftDerivExprRule.comp {
  -- name := "Chain rule for left derivative",
  -- tags := ["_ExprRule_", "LeftDerivExpr", "Comp"]
}

theorem RightDerivExprRule.comp
  : D₊ (f ↑∘ g) x₀ =? D f (g x₀) * D₊ g x₀
:= sorry

theorem_info RightDerivExprRule.comp {
  -- name := "Chain rule for right derivative",
  -- tags := ["_ExprRule_", "RightDerivExpr", "Comp"]
}
-/

end Calculus_21


open Lean.Elab.Tactic (evalTactic) in section

local elab "deriv_smul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.smul
  | apply DerivExprRule.smul'
  | apply LeftDerivExprRule.smul
  | apply LeftDerivExprRule.smul'
  | apply RightDerivExprRule.smul
  | apply RightDerivExprRule.smul'
)

macro "deriv_smul" : tactic => `(tactic|
  first
  | deriv_smul_rules
  | gcongr; all_goals deriv_smul_rules
  | fail "Failed to apply:
  `DerivExprRule.smul` , `DerivExprRule.smul'` ,
  `LeftDerivExprRule.smul` , `LeftDerivExprRule.smul'` ,
  `RightDerivExprRule.smul` , `RightDerivExprRule.smul'`"
)

script_macro «deriv_smul» "deriv_smul" => `(tactic| deriv_smul)
script_info «deriv_smul» {
  templates := [{
    lang := zh, tag := "数乘",
    content := ""
  }, {
    lang := en, tag := "Scalar Multiplication",
    content := ""
  }]
}

local elab "deriv_add_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.add
  | apply LeftDerivExprRule.add
  | apply RightDerivExprRule.add
)

macro "deriv_add" : tactic => `(tactic|
  first
  | deriv_add_rules
  | gcongr; all_goals deriv_add_rules
  | fail "Failed to apply:
  `DerivExprRule.add` ,
  `LeftDerivExprRule.add` ,
  `RightDerivExprRule.add`"
)

script_macro «deriv_add» "deriv_add" => `(tactic| deriv_add)
script_info «deriv_add» {
  templates := [{
    lang := zh, tag := "加法",
    content := ""
  }, {
    lang := en, tag := "Addition",
    content := ""
  }]
}

local elab "deriv_neg_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.neg
  | apply LeftDerivExprRule.neg
  | apply RightDerivExprRule.neg
)

macro "deriv_neg" : tactic => `(tactic|
  first
  | deriv_neg_rules
  | gcongr; all_goals deriv_neg_rules
  | fail "Failed to apply:
  `DerivExprRule.neg` ,
  `LeftDerivExprRule.neg` ,
  `RightDerivExprRule.neg`"
)

script_macro «deriv_neg» "deriv_neg" => `(tactic| deriv_neg)
script_info «deriv_neg» {
  templates := [{
    lang := zh, tag := "取负",
    content := ""
  }, {
    lang := en, tag := "Negation",
    content := ""
  }]
}

local elab "deriv_sub_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.sub
  | apply LeftDerivExprRule.sub
  | apply RightDerivExprRule.sub
)

macro "deriv_sub" : tactic => `(tactic|
  first
  | deriv_sub_rules
  | gcongr; all_goals deriv_sub_rules
  | fail "Failed to apply:
  `DerivExprRule.sub` ,
  `LeftDerivExprRule.sub` ,
  `RightDerivExprRule.sub`"
)

script_macro «deriv_sub» "deriv_sub" => `(tactic| deriv_sub)
script_info «deriv_sub» {
  templates := [{
    lang := zh, tag := "减法",
    content := ""
  }, {
    lang := en, tag := "Subtraction",
    content := ""
  }]
}

local elab "deriv_mul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.mul
  | apply LeftDerivExprRule.mul
  | apply RightDerivExprRule.mul
)

macro "deriv_mul" : tactic => `(tactic|
  first
  | deriv_mul_rules
  | gcongr; all_goals deriv_mul_rules
  | fail "Failed to apply:
  `DerivExprRule.mul` ,
  `LeftDerivExprRule.mul` ,
  `RightDerivExprRule.mul`"
)

script_macro «deriv_mul» "deriv_mul" => `(tactic| deriv_mul)
script_info «deriv_mul» {
  templates := [{
    lang := zh, tag := "乘法",
    content := ""
  }, {
    lang := en, tag := "Multiplication",
    content := ""
  }]
}

local elab "deriv_npow_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.npow
  | apply LeftDerivExprRule.npow
  | apply RightDerivExprRule.npow
)

macro "deriv_npow" : tactic => `(tactic|
  first
  | deriv_npow_rules
  | gcongr; all_goals deriv_npow_rules
  | fail "Failed to apply:
  `DerivExprRule.npow` ,
  `LeftDerivExprRule.npow` ,
  `RightDerivExprRule.npow`"
)

script_macro «deriv_npow» "deriv_npow" => `(tactic| deriv_npow)
script_info «deriv_npow» {
  templates := [{
    lang := zh, tag := "自然数幂",
    content := ""
  }, {
    lang := en, tag := "Natural Number Power",
    content := ""
  }]
}

local elab "deriv_inv_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.inv
  | apply LeftDerivExprRule.inv
  | apply RightDerivExprRule.inv
)

macro "deriv_inv" : tactic => `(tactic|
  first
  | deriv_inv_rules
  | gcongr; all_goals deriv_inv_rules
  | fail "Failed to apply:
  `DerivExprRule.inv` ,
  `LeftDerivExprRule.inv` ,
  `RightDerivExprRule.inv`"
)

script_macro «deriv_inv» "deriv_inv" => `(tactic| deriv_inv)
script_info «deriv_inv» {
  templates := [{
    lang := zh, tag := "倒数",
    content := ""
  }, {
    lang := en, tag := "Reciprocal",
    content := ""
  }]
}

local elab "deriv_div_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.div
  | apply LeftDerivExprRule.div
  | apply RightDerivExprRule.div
)

macro "deriv_div" : tactic => `(tactic|
  first
  | deriv_div_rules
  | gcongr; all_goals deriv_div_rules
  | fail "Failed to apply:
  `DerivExprRule.div` ,
  `LeftDerivExprRule.div` ,
  `RightDerivExprRule.div`"
)

script_macro «deriv_div» "deriv_div" => `(tactic| deriv_div)
script_info «deriv_div» {
  templates := [{
    lang := zh, tag := "除法",
    content := ""
  }, {
    lang := en, tag := "Division",
    content := ""
  }]
}

local elab "deriv_comp_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.comp
  | apply LeftDerivExprRule.comp
  | apply RightDerivExprRule.comp
)

macro "deriv_comp" : tactic => `(tactic|
  first
  | deriv_comp_rules
  | gcongr; all_goals deriv_comp_rules
  | fail "Failed to apply:
  `DerivExprRule.comp` ,
  `LeftDerivExprRule.comp` ,
  `RightDerivExprRule.comp`"
)

script_macro «deriv_comp» "deriv_comp" => `(tactic| deriv_comp)
script_info «deriv_comp» {
  templates := [{
    lang := zh, tag := "链式法则",
    content := ""
  }, {
    lang := en, tag := "Chain Rule",
    content := ""
  }]
}

end
