/-
    «Calculus_21».Derivative.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Tactics.Rules
import «Calculus_21».Limit.Tactics.Equiv
import «Calculus_21».Limit.Tactics.Subst
set_option pageBuild true


/-! # Elementary Functions' Derivatives -/

section
variable {x₀ : ℝ}

#page theorem DerivExprRule.const {C : ℝ}
  : D (fun _x ↦ C) x₀ = the 0
:= script
  calc
    D (fun _x ↦ C) x₀  =  lim x₀ fun x ↦ (C - C) / (x - x₀)
                          := rfl
    _                  =  lim x₀ fun _x ↦ 0
                          := by lim_congr 1; grind
    _                  =  the 0
                          := by lim_cont

/-
theorem_info DerivExprRule.const {
  name := "Constant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Constant"]
}
-/

#page theorem LeftDerivExprRule.const {C : ℝ}
  : D₋ (fun _x ↦ C) x₀ = the 0
:= sorry

/-
theorem_info LeftDerivExprRule.const {
  name := "Constant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Constant"]
}
-/

#page theorem RightDerivExprRule.const {C : ℝ}
  : D₊ (fun _x ↦ C) x₀ = the 0
:= sorry

/-
theorem_info RightDerivExprRule.const {
  name := "Constant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Constant"]
}
-/

#page theorem Deriv.const (C : ℝ)
  : ∀ x, Deriv (Const C) x 0
:= sorry

/-
theorem_info Deriv.const {
  name := "Constant function's derivative",
  tags := ["Deriv", "Constant"]
}
-/

#page theorem LeftDeriv.const (C : ℝ)
  : ∀ x, LeftDeriv (Const C) x 0
:= (Deriv.toLeft <| Deriv.const C ·)

/-
theorem_info LeftDeriv.const {
  name := "Constant function's left derivative",
  tags := ["LeftDeriv", "Constant"]
}
-/

#page theorem RightDeriv.const (C : ℝ)
  : ∀ x, RightDeriv (Const C) x 0
:= (Deriv.toRight <| Deriv.const C ·)

/-
theorem_info RightDeriv.const {
  name := "Constant function's right derivative",
  tags := ["RightDeriv", "Constant"]
}
-/

#page theorem DerivExprRule.ident
  : D (fun x ↦ x) x₀ = the 1
:= script
  calc
    D (fun x ↦ x) x₀  = lim x₀ fun x ↦ (x - x₀) / (x - x₀)
                        := rfl
    _                 = lim x₀ fun _x ↦ 1
                        := by lim_congr 1; grind
    _                 = the 1
                        := by lim_cont

/-
theorem_info DerivExprRule.ident {
  name := "Identity function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Identity"]
}
-/

#page theorem LeftDerivExprRule.ident
  : D₋ (fun x ↦ x) x₀ = the 1
:= sorry

/-
theorem_info LeftDerivExprRule.ident {
  name := "Identity function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Identity"]
}
-/

#page theorem RightDerivExprRule.ident
  : D₊ (fun x ↦ x) x₀ = the 1
:= sorry

/-
theorem_info RightDerivExprRule.ident {
  name := "Identity function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Identity"]
}
-/

#page theorem Deriv.ident
  : ∀ x, Deriv Ident x 1
:= sorry

/-
theorem_info Deriv.ident {
  name := "Identity function's derivative",
  tags := ["Deriv", "Identity"]
}
-/

#page theorem LeftDeriv.ident
  : ∀ x, LeftDeriv Ident x 1
:= (Deriv.toLeft <| Deriv.ident ·)

/-
theorem_info LeftDeriv.ident {
  name := "Identity function's left derivative",
  tags := ["LeftDeriv", "Identity"]
}
-/

#page theorem RightDeriv.ident
  : ∀ x, RightDeriv Ident x 1
:= (Deriv.toRight <| Deriv.ident ·)

/-
theorem_info RightDeriv.ident {
  name := "Identity function's right derivative",
  tags := ["RightDeriv", "Identity"]
}
-/

theorem DerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D (fun x ↦ |x|) x₀ = the (x₀ / (Abs ~x₀))
:= script
  cases_by lt_or_gt_of_ne h_x₀
  | left => calc
      D (fun x ↦ |x|) x₀  = lim x₀ fun _x ↦ -1
                            := by lim_congr -x₀; grind
      _                   = the (-1)
                            := by lim_cont
      _                   = the (Real.strictDiv x₀ (Abs ~x₀) (sorry))
                            := by congr; sorry -- grind
  | right => calc
      D (fun x ↦ |x|) x₀  = lim x₀ fun _x ↦ 1
                            := by lim_congr x₀; grind
      _                   = the 1
                            := by lim_cont
      _                   = the (Real.strictDiv x₀ (Abs ~x₀) (sorry))
                            := by congr; sorry -- grind

/-
theorem_info DerivExprRule.abs {
  name := "Absolute value function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Abs"]
}
-/

#page theorem LeftDerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D₋ (fun x ↦ |x|) x₀ = the (Real.strictDiv x₀ (Abs ~x₀) (sorry))
:= sorry

/-
theorem_info LeftDerivExprRule.abs {
  name := "Absolute value function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Abs"]
}
-/

#page theorem RightDerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D₊ (fun x ↦ |x|) x₀ = the (Real.strictDiv x₀ (Abs ~x₀) (sorry))
:= sorry

/-
theorem_info RightDerivExprRule.abs {
  name := "Absolute value function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Abs"]
}
-/

#page theorem Deriv.abs
  : ∀ x : Iii, (x : ℝ) ≠ 0 → Deriv Abs x (Real.strictDiv ↑x (Abs x) (sorry))
:= sorry

/-
theorem_info Deriv.abs {
  name := "Absolute value function's derivative",
  tags := ["Deriv", "Abs"]
}
-/

#page theorem LeftDeriv.abs
  : ∀ x : Iii, (x : ℝ) ≠ 0 → LeftDeriv Abs x (Real.strictDiv ↑x (Abs x) (sorry))
:= (Deriv.toLeft <| Deriv.abs · ·)

/-
theorem_info LeftDeriv.abs {
  name := "Absolute value function's left derivative",
  tags := ["LeftDeriv", "Abs"]
}
-/

#page theorem RightDeriv.abs
  : ∀ x : Iii, (x : ℝ) ≠ 0 → RightDeriv Abs x (Real.strictDiv ↑x (Abs x) (sorry))
:= (Deriv.toRight <| Deriv.abs · ·)

/-
theorem_info RightDeriv.abs {
  name := "Absolute value function's right derivative",
  tags := ["RightDeriv", "Abs"]
}
-/

#page theorem DerivExprRule.sqrt
    (h_x₀ : x₀ > 0)
  : D (fun x ↦ √x) x₀ = the (2 * Sqrt ~x₀)⁻¹'
:= script
  calc
    D (fun x ↦ √x) x₀ = lim x₀ fun x ↦ (√x - √x₀) / (x - x₀)
                        := rfl
    _                 = lim x₀ fun x ↦ 1 / (√x + √x₀)
                        := by lim_congr x₀; grind
    _                 = the (Sqrt ~x₀ + Sqrt ~x₀)⁻¹'
                        := by sorry -- lim_cont
    _                 = the (2 * Sqrt ~x₀)⁻¹'
                        := by grind

/-
theorem_info DerivExprRule.sqrt {
  name := "Square root function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sqrt"]
}
-/

#page theorem LeftDerivExprRule.sqrt
    (h_dom : x₀ > 0)
  : D₋ (fun x ↦ √x) x₀ = the (2 * Sqrt ~x₀)⁻¹'
:= sorry -- DerivExprRule.sqrt h_dom

/-
theorem_info LeftDerivExprRule.sqrt {
  name := "Square root function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sqrt"]
}
-/

#page theorem RightDerivExprRule.sqrt
    (h_dom : x₀ > 0)
  : D₊ (fun x ↦ √x) x₀ = the (2 * Sqrt ~x₀)⁻¹'
:= sorry -- DerivExprRule.sqrt h_dom

/-
theorem_info RightDerivExprRule.sqrt {
  name := "Square root function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sqrt"]
}
-/

/-
theorem Deriv.sqrt
  : ∀ x > 0, Deriv Sqrt x (2 * √x)⁻¹
:= sorry

/-
theorem_info Deriv.sqrt {
  name := "Square root function's derivative",
  tags := ["Deriv", "Sqrt"]
}
-/

theorem LeftDeriv.sqrt
  : ∀ x > 0, LeftDeriv Sqrt x (2 * √x)⁻¹
:= (Deriv.toLeft <| Deriv.sqrt · ·)

/-
theorem_info LeftDeriv.sqrt {
  name := "Square root function's left derivative",
  tags := ["LeftDeriv", "Sqrt"]
}
-/

theorem RightDeriv.sqrt
  : ∀ x > 0, RightDeriv Sqrt x (2 * √x)⁻¹
:= (Deriv.toRight <| Deriv.sqrt · ·)

/-
theorem_info RightDeriv.sqrt {
  name := "Square root function's right derivative",
  tags := ["RightDeriv", "Sqrt"]
}
-/

/-- Power Function's Derivative for `n : ℤ` (Expression)
    - Junk value `0 ^ 0 = 1` will be used if `n = 1 ∧ x₀ = 0`. -/
theorem DerivExprRule.Power_ℤ
    (h_dom : n > 0 ∨ x₀ ≠ 0)
  : D (_root_.npow n) x₀ = the (n * x₀ ^ (n - 1))
:= sorry /-script
  have hnat : ∀ m : ℕ, D (fun x : ℝ => x ^ m) x₀ = the (m * x₀ ^ (m - 1)) := script
    intro m
    change_to =?
    calc
      _  =? the (m : ℝ) * D (fun x ↦ x) x₀ * the (x₀ ^ (m - 1))
            := by deriv_npow
      _  =  the (m * x₀ ^ (m - 1))
             := by rw [Ident]; expr_simp; grind
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      have heq : _root_.npow (Int.ofNat 0) = fun _ ↦ 1 := rfl
      rw [heq]
      convert (DerivExprRule.const) using 1
      norm_num
    | succ m =>
      change D (fun x ↦ x ^ (↑(m + 1) : ℤ)) x₀ = the _
      simp only [zpow_natCast]
      simpa [npow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
        show (m + 1) - 1 = m by omega] using hnat (m + 1)
  | negSucc m =>
    have hp : x₀ ^ (m + 1) ≠ 0 := pow_ne_zero _ (h_dom.resolve_left (by omega))
    change_to =?
    calc
      _  =  D ((fun x ↦ x ^ (m + 1))⁻¹) x₀
            := rfl
      _  =? - D (fun x ↦ x ^ (m + 1)) x₀ / the ((x₀ ^ (m + 1)) ^ 2)
            := by deriv_inv
      _  = the (-(↑(m + 1) * x₀ ^ m) / (x₀ ^ (m + 1)) ^ 2)
            := by rw [hnat (m + 1)]; expr_simp
      _  =  the ((Int.negSucc m) * x₀ ^ (Int.negSucc m - 1))
            := by
              congr 1
              rw [show Int.negSucc m - 1 = Int.negSucc (m + 1) by omega, zpow_negSucc]
              simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, pow_succ]
              grind-/

/-
theorem_info DerivExprRule.Power_ℤ {
  name := "Integer power function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sqrt"]
}
-/

/-- Power Function's Left Derivative for `n : ℤ` (Expression)
    - Junk value `0 ^ 0 = 1` will be used if `n = 1 ∧ x₀ = 0`. -/
theorem LeftDerivExprRule.Power_ℤ
    (h_dom : n > 0 ∨ x₀ ≠ 0)
  : D₋ (_root_.npow n) x₀ = the (n * x₀ ^ (n - 1))
:= sorry -- DerivExprRule.Power_ℤ h_dom

/-- Power Function's Right Derivative for `n : ℤ` (Expression)
    - Junk value `0 ^ 0 = 1` will be used if `n = 1 ∧ x₀ = 0`. -/
theorem RightDerivExprRule.Power_ℤ
    (h_dom : n > 0 ∨ x₀ ≠ 0)
  : D₊ (_root_.npow n) x₀ = the (n * x₀ ^ (n - 1))
:= sorry -- DerivExprRule.Power_ℤ h_dom

/-- Power Function's Derivative for `n : ℤ`
    - Junk value `0 ^ 0 = 1` will be used if `n = 1 ∧ x = 0`. -/
theorem Deriv.Power_ℤ
  : ∀ x ∈ { x : ℝ | n > 0 ∨ x ≠ 0 }, Deriv (NPower n) x (n * x ^ (n - 1))
:= by
  intro x h_x
  use_expr
  · rcases h_x with hn | h_x
    · change ∃ δ > 0, Nbhd x δ ⊆ (NPower n).domain
      rw [NPower, if_pos hn]
      exact ⟨1, by norm_num, by simp⟩
    · change ∃ δ > 0, Nbhd x δ ⊆ (NPower n).domain
      unfold NPower
      split_ifs with hn
      · script_exists 1 with by norm_num
        simp
      · script_exists |x| / 2 with by positivity
        intro y hy
        change y ≠ 0
        intro hy0
        simp only [mem_Nbhd] at hy
        rcases hy with ⟨hlo, hhi, _⟩
        rw [hy0] at hlo hhi
        rcases lt_or_gt_of_ne h_x with h | h
        · rw [abs_of_neg h] at hlo hhi
          linarith
        · rw [abs_of_pos h] at hlo hhi
          linarith
  · sorry

-/
theorem DerivExprRule.exp
  : D (fun x ↦ Real.exp x) x₀ = the (Exp ~x₀)
:= script
  change_to =.
  calc
    D (fun x ↦ Real.exp x) x₀
       =  lim x₀ fun x ↦ (Real.exp x - Real.exp x₀) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ Real.exp x₀ * ((Real.exp (x - x₀) - 1) / (x - x₀))
          := by lim_congr 1; rw [mul_div_assoc', mul_sub, ← Real.exp_add]; grind
    _  =. the (Real.exp x₀) * (lim x₀ fun x ↦ (Real.exp (x - x₀) - 1) / (x - x₀))
          := by lim_smul
    _  =  the (Real.exp x₀) * (lim x₀ fun x ↦ (x - x₀) / (x - x₀))
          := by sorry -- lim_equiv
    _  =  the (Real.exp x₀) * (lim x₀ fun _ ↦ 1)
          := by sorry -- lim_congr 1; grind
    _  =  the (Real.exp x₀)
          := by lim_cont

/-
theorem_info DerivExprRule.exp {
  name := "Natural exponential function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Exp"]
}
-/

theorem LeftDerivExprRule.exp
  : D₋ (fun x ↦ Real.exp x) x₀ = the (Exp ~x₀)
:= sorry -- DerivExprRule.exp

/-
theorem_info LeftDerivExprRule.exp {
  name := "Natural exponential function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Exp"]
}
-/

theorem RightDerivExprRule.exp
  : D₊ (fun x ↦ Real.exp x) x₀ = the (Exp ~x₀)
:= sorry -- DerivExprRule.exp

/-
theorem_info RightDerivExprRule.exp {
  name := "Natural exponential function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Exp"]
}
-/

theorem Deriv.exp
  : ∀ x, Deriv Exp x (Exp ~x)
:= sorry

/-
theorem_info Deriv.exp {
  name := "Natural exponential function's derivative",
  tags := ["Deriv", "Exp"]
}
-/

theorem LeftDeriv.exp
  : ∀ x, LeftDeriv Exp x (Exp ~x)
:= (Deriv.toLeft <| Deriv.exp ·)

/-
theorem_info LeftDeriv.exp {
  name := "Natural exponential function's left derivative",
  tags := ["LeftDeriv", "Exp"]
}
-/

theorem RightDeriv.exp
  : ∀ x, RightDeriv Exp x (Exp ~x)
:= (Deriv.toRight <| Deriv.exp ·)

/-
theorem_info RightDeriv.exp {
  name := "Natural exponential function's right derivative",
  tags := ["RightDeriv", "Exp"]
}
-/

theorem DerivExprRule.expow {a : ℝ}
    (h_dom : a > 0)
  : D (fun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ Real.exp (Real.log a * x)) x₀
          := by congr; funext; rw [Real.rpow_def_of_pos h_dom]
    _  =? D Real.exp (Real.log a * x₀) * D (fun x ↦ Real.log a * x) x₀
          := by sorry -- deriv_comp
    _  =. D Real.exp (Real.log a * x₀) * (the (Real.log a) * D (fun x ↦ x) x₀)
          := by sorry -- deriv_smul
    _  =  the (Real.log a * a ^ x₀)
          := by sorry
            -- rw [Exp, Ident]
            -- rw [Real.rpow_def_of_pos h_dom]; expr_simp; grind

/-
theorem_info DerivExprRule.expow {
  name := "Exponential function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Expow"]
}
-/

theorem LeftDerivExprRule.expow {a : ℝ}
    (h_dom : a > 0)
  : D₋ (fun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= sorry -- DerivExprRule.expow h_dom

/-
theorem_info LeftDerivExprRule.expow {
  name := "Exponential function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Expow"]
}
-/

theorem RightDerivExprRule.expow {a : ℝ}
    (h_dom : a > 0)
  : D₊ (fun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= sorry -- DerivExprRule.expow h_dom

/-
theorem_info RightDerivExprRule.expow {
  name := "Exponential function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Expow"]
}
-/

theorem Deriv.expow (a : {x // x > 0})
  : ∀ x, Deriv (Expow a) x (Real.log a * (a : ℝ) ^ (x : ℝ))
:= sorry

/-
theorem_info Deriv.expow {
  name := "Exponential function's derivative",
  tags := ["Deriv", "Expow"]
}
-/

theorem LeftDeriv.expow (a : {x // x > 0})
  : ∀ x, LeftDeriv (Expow a) x (Real.log a * (a : ℝ) ^ (x : ℝ))
:= (Deriv.toLeft <| Deriv.expow a ·)

/-
theorem_info LeftDeriv.expow {
  name := "Exponential function's left derivative",
  tags := ["LeftDeriv", "Expow"]
}
-/

theorem RightDeriv.expow (a : {x // x > 0})
  : ∀ x, RightDeriv (Expow a) x (Real.log a * (a : ℝ) ^ (x : ℝ))
:= (Deriv.toRight <| Deriv.expow a ·)

/-
theorem_info RightDeriv.expow {
  name := "Exponential function's right derivative",
  tags := ["RightDeriv", "Expow"]
}
-/

theorem DerivExprRule.log
    (h_dom : x₀ > 0)
  : D (fun x ↦ Real.log x) x₀ = the x₀⁻¹'
:= script
  change_to =?
  calc
    _  =  lim x₀ fun x ↦ (Real.log x - Real.log x₀) / (x - x₀)
          := rfl
    _  =  lim x₀ fun x ↦ Real.log (1 + (x - x₀) / x₀) / (x - x₀)
          := by
            lim_congr' x₀ / 2
            rw [← Real.log_div (by linarith) h_dom.ne']; grind
    _  =? lim? (lim x₀ fun x ↦ x - x₀) fun u ↦ Real.log (1 + u / x₀) / u
          := by sorry -- lim_subst
    _  =  lim 0 fun u ↦ Real.log (1 + u / x₀) / u
          := by sorry -- lim_cont; norm_num [UniversalLimitExpr]
    _  =  lim 0 fun u ↦ x₀⁻¹ * Real.log (1 + u / x₀) / (u / x₀)
          := by lim_congr 1; grind
    _  =  lim 0 fun u ↦ x₀⁻¹ * (u / x₀) / (u / x₀)
          := by sorry -- lim_equiv
    _  =  lim 0 fun u ↦ x₀⁻¹
          := by lim_congr 1; grind
    _  =  the x₀⁻¹
          := by lim_cont

/-
theorem_info DerivExprRule.log {
  name := "Natural logarithm function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Ln"]
}
-/

theorem LeftDerivExprRule.log
    (h_dom : x₀ > 0)
  : D₋ (fun x ↦ Real.log x) x₀ = the x₀⁻¹'
:= sorry -- DerivExprRule.log h_dom

/-
theorem_info LeftDerivExprRule.log {
  name := "Natural logarithm function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Ln"]
}
-/

theorem RightDerivExprRule.log
    (h_dom : x₀ > 0)
  : D₊ (fun x ↦ Real.log x) x₀ = the x₀⁻¹'
:= sorry -- DerivExprRule.log h_dom

/-
theorem_info RightDerivExprRule.log {
  name := "Natural logarithm function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Ln"]
}
-/

theorem Deriv.log
  : ∀ x > 0, Deriv Ln x x⁻¹
:= sorry

/-
theorem_info Deriv.log {
  name := "Natural logarithm function's derivative",
  tags := ["Deriv", "Ln"]
}
-/

theorem LeftDeriv.log
  : ∀ x > 0, LeftDeriv Ln x x⁻¹
:= (Deriv.toLeft <| Deriv.log · ·)

/-
theorem_info LeftDeriv.log {
  name := "Natural logarithm function's left derivative",
  tags := ["LeftDeriv", "Ln"]
}
-/

theorem RightDeriv.log
  : ∀ x > 0, RightDeriv Ln x x⁻¹
:= (Deriv.toRight <| Deriv.log · ·)

/-
theorem_info RightDeriv.log {
  name := "Natural logarithm function's right derivative",
  tags := ["RightDeriv", "Ln"]
}
-/

theorem DerivExprRule.Log
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D (fun x ↦ Real.log x) x₀ = the (Real.log a * x₀)⁻¹
:= script
  change_to =.
  calc
    _  =  D (fun x ↦ (Real.log a)⁻¹ * Real.log x) x₀
          := by grind
    _  =. the (Real.log a)⁻¹ * D Real.log x₀
          := by deriv_smul
    _  =. the (Real.log a)⁻¹ * the x₀⁻¹
          := by rw [Ln h_dom.1]
    _  =  the (Real.log a * x₀)⁻¹
          := by expr_simp; grind

/-
theorem_info DerivExprRule.Log {
  name := "Logarithm function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Log"]
}
-/

theorem LeftDerivExprRule.Log
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D₋ (fun x ↦ Real.log x) x₀ = the (Real.log a * x₀)⁻¹
:= sorry -- DerivExprRule.Log h_dom

/-
theorem_info LeftDerivExprRule.Log {
  name := "Logarithm function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Log"]
}
-/

theorem RightDerivExprRule.Log
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D₊ (fun x ↦ Real.log x) x₀ = the (Real.log a * x₀)⁻¹
:= sorry -- DerivExprRule.Log h_dom

/-
theorem_info RightDerivExprRule.Log {
  name := "Logarithm function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Log"]
}
-/

theorem Deriv.Log
    (h_dom : a > 0 ∧ a ≠ 1)
  : ∀ x > 0, Deriv (Log a) x (Real.log a * x)⁻¹
:= script
  intro x h_x
  use_expr
  · exists x / 2 with by positivity
    intro a h_a
    simp [mem_Ioi, mem_Nbhd] at h_a ⊢
    linarith
  · apply DerivExprRule.Log ⟨h_x, h_dom⟩

/-
theorem_info Deriv.Log {
  name := "Logarithm function's derivative",
  tags := ["Deriv", "Log"]
}
-/

theorem LeftDeriv.Log
    (h_dom : a > 0 ∧ a ≠ 1)
  : ∀ x > 0, LeftDeriv (Log a) x (Real.log a * x)⁻¹
:= (Deriv.toLeft <| Deriv.Log h_dom · ·)

/-
theorem_info LeftDeriv.Log {
  name := "Logarithm function's left derivative",
  tags := ["LeftDeriv", "Log"]
}
-/

theorem RightDeriv.Log
    (h_dom : a > 0 ∧ a ≠ 1)
  : ∀ x > 0, RightDeriv (Log a) x (Real.log a * x)⁻¹
:= (Deriv.toRight <| Deriv.Log h_dom · ·)

/-
theorem_info RightDeriv.Log {
  name := "Logarithm function's right derivative",
  tags := ["RightDeriv", "Log"]
}
-/

/-
/-- Power Function's Derivative (Expression) -/
theorem DerivExprRule.Power
    (h_dom : x₀ > 0)
  : D (pow a) x₀ = the (a * x₀ ^ (a - 1))
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ exp (a * Real.log x)) x₀
          := by
            lim_congr' x₀
            rename_i x _ _ _
            recover_form
            change (x ^ a - x₀ ^ a) / (x - x₀)
              = (exp (a * Real.log x) - exp (a * Real.log x₀)) / (x - x₀)
            rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos h_dom]
            grind
    _  =? D exp ((a • Real.log) x₀) * D (a • Real.log) x₀
          := by deriv_comp
    _  =. D exp ((a • Real.log) x₀) * (the a * D Real.log x₀)
          := by deriv_smul
    _  =  the (exp (a * Real.log x₀) * (a * x₀⁻¹))
          := by rw [Exp, Ln h_dom]; expr_simp
    _  =  the (a * x₀ ^ (a - 1))
          := by
            recover_form
            rw [Real.rpow_sub h_dom, Real.rpow_one, Real.rpow_def_of_pos h_dom]
            grind

/-- Power Function's Derivative for `x > 0` -/
protected theorem Deriv.Power
  : ∀ x > 0, Deriv (Power a) x (a * x ^ (a - 1))
:= by
  intro x h_x
  use_expr
  · refine ⟨x / 2, by positivity, ?_⟩
    intro y hy
    simp only [mem_Nbhd] at hy
    have hypos : 0 < y := by linarith [hy.1]
    change y ∈ (if a > 0 then (⟨pow a, Ici 0⟩ : RFunction)
      else ⟨pow a, Ioi 0⟩).domain
    split_ifs
    · exact hypos.le
    · exact hypos
  · convert DerivExprRule.Power h_x using 1
    change D (if a > 0 then (⟨pow a, Ici 0⟩ : RFunction)
      else ⟨pow a, Ioi 0⟩).map x = D (pow a) x
    split_ifs <;> rfl

/-- Power Function's Left Derivative (Expression) -/
theorem LeftDerivExprRule.Power
    (h_dom : x₀ > 0)
  : D₋ (pow a) x₀ = the (a * x₀ ^ (a - 1))
:= sorry -- DerivExprRule.Power h_dom

/-- Power Function's Right Derivative (Expression)
    - Junk value `0 ^ 0 =. 1` will be used if `a =. 1 ∧ x₀ = 0`. -/
theorem RightDerivExprRule.Power
    (h_dom : x₀ > 0 ∨ (a ≥ 1 ∧ x₀ = 0))
  : D₊ (pow a) x₀ = the (a * x₀ ^ (a - 1))
:= by
  rcases h_dom with h_x | ⟨ha, h_x⟩
  · apply sorry -- DerivExprRule.Power h_x
  subst x₀
  by_cases h : a = 1
  · subst a
    change D₊ (fun x : ℝ ↦ x ^ (1 : ℝ)) 0 = the (1 * (0 : ℝ) ^ (1 - 1))
    have heq : (fun x : ℝ ↦ x ^ (1 : ℝ)) = (fun x ↦ x) := by
      funext x
      exact Real.rpow_one x
    rw [heq]
    simpa using (RightDerivExprRule.ident (x₀ := 0))
  · have ha' : 1 < a := lt_of_le_of_ne ha (Ne.symm h)
    calc
      _ = lim₊ 0 (fun x : ℝ ↦ x ^ (a - 1)) := by
        unfold RightDerivExpr
        apply RightLimitExprRule.ncongr
        refine ⟨1, by norm_num, ?_⟩
        intro x h_x
        have h_xpos : 0 < x := h_x.1
        change (x ^ a - (0 : ℝ) ^ a) / (x - 0) = x ^ (a - 1)
        rw [Real.zero_rpow (ne_of_gt (by linarith : 0 < a))]
        simp only [sub_zero]
        rw [Real.rpow_sub h_xpos, Real.rpow_one]
      _ = the ((0 : ℝ) ^ (a - 1)) := by
        exact RightLimitExprRule.power (Or.inr ⟨by linarith, rfl⟩)
      _ = the (a * (0 : ℝ) ^ (a - 1)) := by
        rw [Real.zero_rpow (ne_of_gt (sub_pos.mpr ha'))]
        simp

/-- Power Function's Right Derivative at `0` -/
theorem RightDeriv.Power_0
    (h_dom : a > 1)
  : RightDeriv (Power a) 0 0
:= by
  use_expr
  · refine ⟨1, by norm_num, ?_⟩
    intro x h_x
    change x ∈ (Power a).domain
    rw [Power, if_pos (by linarith : a > 0)]
    exact le_of_lt h_x.1
  · convert RightDerivExprRule.Power (Or.inr ⟨by linarith, rfl⟩) using 1
    · change D₊ (if a > 0 then (⟨pow a, Ici 0⟩ : RFunction)
        else ⟨pow a, Ioi 0⟩).map 0 = D₊ (pow a) 0
      rw [if_pos (by linarith : a > 0)]
    · simp only [Real.zero_rpow (ne_of_gt (sub_pos.mpr h_dom)), mul_zero]

-/

theorem DerivExprRule.sin
  : D (fun x ↦ Real.sin x) x₀ = the (Cos ~x₀)
:= script
  change_to =.
  calc
    D (fun x ↦ Real.sin x) x₀
       =  lim x₀ fun x ↦ (Real.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * Real.cos ((x + x₀) / 2)
          := by lim_congr 1; rw [Real.sin_sub_sin]; grind
    _  =. lim x₀ (fun x ↦ Real.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (fun x ↦ Real.cos ((x + x₀) / 2))
          := by lim_mul
    _  =  lim x₀ (fun x ↦ ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (fun x ↦ Real.cos ((x + x₀) / 2))
          := sorry -- by lim_equiv
    _  =  lim x₀ (fun _ ↦ 1) * lim x₀ (fun x ↦ Real.cos ((x + x₀) / 2))
          := sorry -- by lim_congr 1; grind
    _  =  the (Cos ~x₀)
          := sorry -- by lim_cont

/-
theorem_info DerivExprRule.sin {
  name := "Sine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sin"]
}
-/

theorem LeftDerivExprRule.sin
  : D₋ (fun x ↦ Real.sin x) x₀ = the (Cos ~x₀)
:= sorry -- DerivExprRule.sin

/-
theorem_info LeftDerivExprRule.sin {
  name := "Sine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sin"]
}
-/

theorem RightDerivExprRule.sin
  : D₊ (fun x ↦ Real.sin x) x₀ = the (Cos ~x₀)
:= sorry -- DerivExprRule.sin

/-
theorem_info RightDerivExprRule.sin {
  name := "Sine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sin"]
}
-/

theorem Deriv.sin
  : ∀ x, Deriv Sin x (Cos x)
:= script
  intro x
  use_expr
  · exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.sin

/-
theorem_info Deriv.sin {
  name := "Sine function's derivative",
  tags := ["Deriv", "Sin"]
}
-/

theorem LeftDeriv.sin
  : ∀ x, LeftDeriv Sin x (Cos x)
:= (Deriv.toLeft <| Deriv.sin ·)

/-
theorem_info LeftDeriv.sin {
  name := "Sine function's left derivative",
  tags := ["LeftDeriv", "Sin"]
}
-/

theorem RightDeriv.sin
  : ∀ x, RightDeriv Sin x (Cos x)
:= (Deriv.toRight <| Deriv.sin ·)

/-
theorem_info RightDeriv.sin {
  name := "Sine function's right derivative",
  tags := ["RightDeriv", "Sin"]
}
-/

theorem DerivExprRule.cos
  : D (fun x ↦ Real.cos x) x₀ = the (- Sin ~x₀)
:= script
  change_to =.
  calc
    D (fun x ↦ Real.cos x) x₀
       =  lim x₀ fun x ↦ (Real.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * (- Real.sin ((x + x₀) / 2))
          := by lim_congr 1; rw [Real.cos_sub_cos]; grind
    _  =. lim x₀ (fun x ↦ Real.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (fun x ↦ - Real.sin ((x + x₀) / 2))
          := by lim_mul
    _  =  lim x₀ (fun x ↦ ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (fun x ↦ - Real.sin ((x + x₀) / 2))
          := by lim_equiv
    _  =  lim x₀ (fun _ ↦ 1) * lim x₀ (fun x ↦ - Real.sin ((x + x₀) / 2))
          := by lim_congr 1; grind
    _  =  the (- Sin ~x₀)
          := by lim_cont

/-
theorem_info DerivExprRule.cos {
  name := "Cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cos"]
}
-/

theorem LeftDerivExprRule.cos
  : D₋ (fun x ↦ Real.cos x) x₀ = the (- Sin ~x₀)
:= sorry -- DerivExprRule.cos

/-
theorem_info LeftDerivExprRule.cos {
  name := "Cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cos"]
}
-/

theorem RightDerivExprRule.cos
  : D₊ (fun x ↦ Real.cos x) x₀ = the (- Sin ~x₀)
:= sorry -- DerivExprRule.cos

/-
theorem_info RightDerivExprRule.cos {
  name := "Cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cos"]
}
-/

theorem Deriv.cos
  : ∀ x, Deriv Cos x (- Sin x)
:= script
  intro x
  use_expr
  · exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.cos

/-
theorem_info Deriv.cos {
  name := "Cosine function's derivative",
  tags := ["Deriv", "Cos"]
}
-/

theorem LeftDeriv.cos
  : ∀ x, LeftDeriv Cos x (- Sin x)
:= (Deriv.toLeft <| Deriv.cos ·)

/-
theorem_info LeftDeriv.cos {
  name := "Cosine function's left derivative",
  tags := ["LeftDeriv", "Cos"]
}
-/

theorem RightDeriv.cos
  : ∀ x, RightDeriv Cos x (- Sin x)
:= (Deriv.toRight <| Deriv.cos ·)

/-
theorem_info RightDeriv.cos {
  name := "Cosine function's right derivative",
  tags := ["RightDeriv", "Cos"]
}
-/

theorem DerivExprRule.tan
    (h_dom : cos x₀ ≠ 0)
  : D tan x₀ = the (sec x₀ ^ 2)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ sin x / cos x) x₀
          := by congr; funext; rw [Real.tan_eq_sin_div_cos]
    _  =? (D sin x₀ * the (cos x₀) - D cos x₀ * the (sin x₀))
            / the (cos x₀ ^ 2)
          := by deriv_div
    _  =  the ((cos x₀ * cos x₀ - (- sin x₀) * sin x₀) / cos x₀ ^ 2)
          := by rw [Sin, Cos]; expr_simp
    _  =  the (sec x₀ ^ 2)
          := by recover_form; grind [Real.sin_sq_add_cos_sq x₀]

/-
theorem_info DerivExprRule.tan {
  name := "Tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Tan"]
}
-/

theorem LeftDerivExprRule.tan
    (h_dom : cos x₀ ≠ 0)
  : D₋ tan x₀ = the (sec x₀ ^ 2)
:= sorry -- DerivExprRule.tan h_dom

/-
theorem_info LeftDerivExprRule.tan {
  name := "Tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Tan"]
}
-/

theorem RightDerivExprRule.tan
    (h_dom : cos x₀ ≠ 0)
  : D₊ tan x₀ = the (sec x₀ ^ 2)
:= sorry -- DerivExprRule.tan h_dom

/-
theorem_info RightDerivExprRule.tan {
  name := "Tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Tan"]
}
-/

theorem Deriv.tan
  : ∀ x ∈ Tan.domain, Deriv Tan x (sec x ^ 2)
:= by
  intro x h_x
  change cos x ≠ 0 at h_x
  use_expr
  · script_exists |cos x| / 2 with by positivity
    intro a ha hzero
    have hdist : |a - x| < |cos x| / 2 := by
      exact (Nbho_abs _).mp (Nbhd_subset_Nbho ha)
    have hbound := Real.abs_cos_sub_cos_le a x
    rw [hzero, zero_sub, abs_neg] at hbound
    linarith [abs_pos.mpr h_x]
  · apply DerivExprRule.tan h_x

/-
theorem_info Deriv.tan {
  name := "Tangent function's derivative",
  tags := ["Deriv", "Tan"]
}
-/

theorem LeftDeriv.tan
  : ∀ x ∈ Tan.domain, LeftDeriv Tan x (sec x ^ 2)
:= (Deriv.toLeft <| Deriv.tan · ·)

/-
theorem_info LeftDeriv.tan {
  name := "Tangent function's left derivative",
  tags := ["LeftDeriv", "Tan"]
}
-/

theorem RightDeriv.tan
  : ∀ x ∈ Tan.domain, RightDeriv Tan x (sec x ^ 2)
:= (Deriv.toRight <| Deriv.tan · ·)

/-
theorem_info RightDeriv.tan {
  name := "Tangent function's right derivative",
  tags := ["RightDeriv", "Tan"]
}
-/

theorem DerivExprRule.cot
    (h_dom : sin x₀ ≠ 0)
  : D cot x₀ = the (- csc x₀ ^ 2)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ cos x / sin x) x₀
          := by congr; funext; rw [Real.cot_eq_cos_div_sin]
    _  =? (D cos x₀ * the (sin x₀) - D sin x₀ * the (cos x₀))
            / the (sin x₀ ^ 2)
          := by deriv_div
    _  =  the (((- sin x₀) * sin x₀ - cos x₀ * cos x₀) / sin x₀ ^ 2)
          := by rw [Cos, Sin]; expr_simp
    _  =  the (- csc x₀ ^ 2)
          := by recover_form; grind [Real.sin_sq_add_cos_sq x₀]

/-
theorem_info DerivExprRule.cot {
  name := "Cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cot"]
}
-/

theorem LeftDerivExprRule.cot
    (h_dom : sin x₀ ≠ 0)
  : D₋ cot x₀ = the (- csc x₀ ^ 2)
:= sorry -- DerivExprRule.cot h_dom

/-
theorem_info LeftDerivExprRule.cot {
  name := "Cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cot"]
}
-/

theorem RightDerivExprRule.cot
    (h_dom : sin x₀ ≠ 0)
  : D₊ cot x₀ = the (- csc x₀ ^ 2)
:= sorry -- DerivExprRule.cot h_dom

/-
theorem_info RightDerivExprRule.cot {
  name := "Cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cot"]
}
-/

theorem Deriv.cot
  : ∀ x ∈ Cot.domain, Deriv Cot x (- csc x ^ 2)
:= by
  intro x h_x
  change sin x ≠ 0 at h_x
  use_expr
  · script_exists |sin x| / 2 with by positivity
    intro a ha hzero
    have hdist : |a - x| < |sin x| / 2 := by
      exact (Nbho_abs _).mp (Nbhd_subset_Nbho ha)
    have hbound := Real.abs_sin_sub_sin_le a x
    rw [hzero, zero_sub, abs_neg] at hbound
    linarith [abs_pos.mpr h_x]
  · apply DerivExprRule.cot h_x

/-
theorem_info Deriv.cot {
  name := "Cotangent function's derivative",
  tags := ["Deriv", "Cot"]
}
-/

theorem LeftDeriv.cot
  : ∀ x ∈ Cot.domain, LeftDeriv Cot x (- csc x ^ 2)
:= (Deriv.toLeft <| Deriv.cot · ·)

/-
theorem_info LeftDeriv.cot {
  name := "Cotangent function's left derivative",
  tags := ["LeftDeriv", "Cot"]
}
-/

theorem RightDeriv.cot
  : ∀ x ∈ Cot.domain, RightDeriv Cot x (- csc x ^ 2)
:= (Deriv.toRight <| Deriv.cot · ·)

/-
theorem_info RightDeriv.cot {
  name := "Cotangent function's right derivative",
  tags := ["RightDeriv", "Cot"]
}
-/

theorem DerivExprRule.sec
    (h_dom : cos x₀ ≠ 0)
  : D sec x₀ = the (tan x₀ * sec x₀)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ (cos x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D cos x₀ / the (cos x₀ ^ 2)
          := by deriv_inv
    _  =  the (- (- sin x₀) / cos x₀ ^ 2)
          := by rw [Cos]; expr_simp
    _  =  the (tan x₀ * sec x₀)
          := by recover_form; rw [Real.tan_eq_sin_div_cos]; grind

/-
theorem_info DerivExprRule.sec {
  name := "Secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sec"]
}
-/

theorem LeftDerivExprRule.sec
    (h_dom : cos x₀ ≠ 0)
  : D₋ sec x₀ = the (tan x₀ * sec x₀)
:= sorry -- DerivExprRule.sec h_dom

/-
theorem_info LeftDerivExprRule.sec {
  name := "Secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sec"]
}
-/

theorem RightDerivExprRule.sec
    (h_dom : cos x₀ ≠ 0)
  : D₊ sec x₀ = the (tan x₀ * sec x₀)
:= sorry -- DerivExprRule.sec h_dom

/-
theorem_info RightDerivExprRule.sec {
  name := "Secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sec"]
}
-/

theorem Deriv.sec
  : ∀ x ∈ Sec.domain, Deriv Sec x (tan x * sec x)
:= by
  intro x h_x
  change cos x ≠ 0 at h_x
  use_expr
  · script_exists |cos x| / 2 with by positivity
    intro y hy hzero
    have hdist : |y - x| < |cos x| / 2 := by
      exact (Nbho_abs _).mp (Nbhd_subset_Nbho hy)
    have hbound := Real.abs_cos_sub_cos_le y x
    rw [hzero, zero_sub, abs_neg] at hbound
    linarith [abs_pos.mpr h_x]
  · apply DerivExprRule.sec h_x

/-
theorem_info Deriv.sec {
  name := "Secant function's derivative",
  tags := ["Deriv", "Sec"]
}
-/

theorem LeftDeriv.sec
  : ∀ x ∈ Sec.domain, LeftDeriv Sec x (tan x * sec x)
:= (Deriv.toLeft <| Deriv.sec · ·)

/-
theorem_info LeftDeriv.sec {
  name := "Secant function's left derivative",
  tags := ["LeftDeriv", "Sec"]
}
-/

theorem RightDeriv.sec
  : ∀ x ∈ Sec.domain, RightDeriv Sec x (tan x * sec x)
:= (Deriv.toRight <| Deriv.sec · ·)

/-
theorem_info RightDeriv.sec {
  name := "Secant function's right derivative",
  tags := ["RightDeriv", "Sec"]
}
-/

theorem DerivExprRule.csc
    (h_dom : sin x₀ ≠ 0)
  : D csc x₀ = the (- cot x₀ * csc x₀)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ (sin x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D sin x₀ / the (sin x₀ ^ 2)
          := by deriv_inv
    _  =  the (- cos x₀ / sin x₀ ^ 2)
          := by rw [Sin]; expr_simp
    _  =  the (- cot x₀ * csc x₀)
          := by recover_form; rw [Real.cot_eq_cos_div_sin]; grind

/-
theorem_info DerivExprRule.csc {
  name := "Cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Csc"]
}
-/

theorem LeftDerivExprRule.csc
    (h_dom : sin x₀ ≠ 0)
  : D₋ csc x₀ = the (- cot x₀ * csc x₀)
:= sorry -- DerivExprRule.csc h_dom

/-
theorem_info LeftDerivExprRule.csc {
  name := "Cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Csc"]
}
-/

theorem RightDerivExprRule.csc
    (h_dom : sin x₀ ≠ 0)
  : D₊ csc x₀ = the (- cot x₀ * csc x₀)
:= sorry -- DerivExprRule.csc h_dom

/-
theorem_info RightDerivExprRule.csc {
  name := "Cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Csc"]
}
-/

theorem Deriv.csc
  : ∀ x ∈ Csc.domain, Deriv Csc x (- cot x * csc x)
:= by
  intro x h_x
  change sin x ≠ 0 at h_x
  use_expr
  · script_exists |sin x| / 2 with by positivity
    intro y hy hzero
    have hdist : |y - x| < |sin x| / 2 := by
      exact (Nbho_abs _).mp (Nbhd_subset_Nbho hy)
    have hbound := Real.abs_sin_sub_sin_le y x
    rw [hzero, zero_sub, abs_neg] at hbound
    linarith [abs_pos.mpr h_x]
  · apply DerivExprRule.csc h_x

/-
theorem_info Deriv.csc {
  name := "Cosecant function's derivative",
  tags := ["Deriv", "Csc"]
}
-/

theorem LeftDeriv.csc
  : ∀ x ∈ Csc.domain, LeftDeriv Csc x (- cot x * csc x)
:= (Deriv.toLeft <| Deriv.csc · ·)

/-
theorem_info LeftDeriv.csc {
  name := "Cosecant function's left derivative",
  tags := ["LeftDeriv", "Csc"]
}
-/

theorem RightDeriv.csc
  : ∀ x ∈ Csc.domain, RightDeriv Csc x (- cot x * csc x)
:= (Deriv.toRight <| Deriv.csc · ·)

/-
theorem_info RightDeriv.csc {
  name := "Cosecant function's right derivative",
  tags := ["RightDeriv", "Csc"]
}
-/

/-

theorem DerivExprRule.sinh
  : D sinh x₀ = the (cosh x₀)
:= script
  claim h_deriv_expneg : D (fun x ↦ exp (-x)) x₀ = the (- exp (-x₀))
  · change_to =?
    calc
      _  =? D exp (-x₀) * D (- ·) x₀
            := by deriv_comp
      _  =. D exp (-x₀) * (- D (·) x₀)
            := by deriv_neg
      _  =  the (- exp (-x₀))
            := by rw [Exp, Ident]; expr_simp; congr; grind
  change_to =.
  calc
    _  =  D (fun x ↦ (1 / 2) * (exp x - exp (-x))) x₀
          := by congr; funext; rw [Real.sinh_eq]; grind
    _  =. the (1 / 2) * D (fun x ↦ exp x - exp (-x)) x₀
          := by deriv_smul
    _  =. the (1 / 2) * (D exp x₀ - D (fun x ↦ exp (-x)) x₀)
          := by deriv_sub
    _  =  the (cosh x₀)
          := by rw [Exp, h_deriv_expneg]; expr_simp; rw [Real.cosh_eq]; grind

/-
theorem_info DerivExprRule.sinh {
  name := "Hyp-sine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sinh"]
}
-/

theorem LeftDerivExprRule.sinh
  : D₋ sinh x₀ = the (cosh x₀)
:= sorry -- DerivExprRule.sinh

/-
theorem_info LeftDerivExprRule.sinh {
  name := "Hyp-sine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sinh"]
}
-/

theorem RightDerivExprRule.sinh
  : D₊ sinh x₀ = the (cosh x₀)
:= sorry -- DerivExprRule.sinh

/-
theorem_info RightDerivExprRule.sinh {
  name := "Hyp-sine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sinh"]
}
-/

theorem Deriv.sinh
  : ∀ x, Deriv Sinh x (cosh x)
:= by
  intro x
  use_expr
  · script_exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.sinh

/-
theorem_info Deriv.sinh {
  name := "Hyp-sine function's derivative",
  tags := ["Deriv", "Sinh"]
}
-/

theorem LeftDeriv.sinh
  : ∀ x, LeftDeriv Sinh x (cosh x)
:= (Deriv.toLeft <| Deriv.sinh ·)

/-
theorem_info LeftDeriv.sinh {
  name := "Hyp-sine function's left derivative",
  tags := ["LeftDeriv", "Sinh"]
}
-/

theorem RightDeriv.sinh
  : ∀ x, RightDeriv Sinh x (cosh x)
:= (Deriv.toRight <| Deriv.sinh ·)

/-
theorem_info RightDeriv.sinh {
  name := "Hyp-sine function's right derivative",
  tags := ["RightDeriv", "Sinh"]
}
-/

theorem DerivExprRule.cosh
  : D cosh x₀ = the (sinh x₀)
:= script
  claim h_deriv_expneg : D (fun x ↦ exp (-x)) x₀ = the (- exp (-x₀))
  · change_to =?
    calc
      _  =? D exp (-x₀) * D (- ·) x₀
            := by deriv_comp
      _  =. D exp (-x₀) * (- D (·) x₀)
            := by deriv_neg
      _  =  the (- exp (-x₀))
            := by rw [Exp, Ident]; expr_simp; congr; grind
  change_to =.
  calc
    _  =  D (fun x ↦ (1 / 2) * (exp x + exp (-x))) x₀
          := by congr; funext; rw [Real.cosh_eq]; grind
    _  =. the (1 / 2) * D (fun x ↦ exp x + exp (-x)) x₀
          := by deriv_smul
    _  =. the (1 / 2) * (D exp x₀ + D (fun x ↦ exp (-x)) x₀)
          := by deriv_add
    _  =  the (sinh x₀)
          := by rw [Exp, h_deriv_expneg]; expr_simp; rw [Real.sinh_eq]; grind

/-
theorem_info DerivExprRule.cosh {
  name := "Hyp-cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cosh"]
}
-/

theorem LeftDerivExprRule.cosh
  : D₋ cosh x₀ = the (sinh x₀)
:= sorry -- DerivExprRule.cosh

/-
theorem_info LeftDerivExprRule.cosh {
  name := "Hyp-cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cosh"]
}
-/

theorem RightDerivExprRule.cosh
  : D₊ cosh x₀ = the (sinh x₀)
:= sorry -- DerivExprRule.cosh

/-
theorem_info RightDerivExprRule.cosh {
  name := "Hyp-cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cosh"]
}
-/

theorem Deriv.cosh
  : ∀ x, Deriv Cosh x (sinh x)
:= by
  intro x
  use_expr
  · script_exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.cosh

/-
theorem_info Deriv.cosh {
  name := "Hyp-cosine function's derivative",
  tags := ["Deriv", "Cosh"]
}
-/

theorem LeftDeriv.cosh
  : ∀ x, LeftDeriv Cosh x (sinh x)
:= (Deriv.toLeft <| Deriv.cosh ·)

/-
theorem_info LeftDeriv.cosh {
  name := "Hyp-cosine function's left derivative",
  tags := ["LeftDeriv", "Cosh"]
}
-/

theorem RightDeriv.cosh
  : ∀ x, RightDeriv Cosh x (sinh x)
:= (Deriv.toRight <| Deriv.cosh ·)

/-
theorem_info RightDeriv.cosh {
  name := "Hyp-cosine function's right derivative",
  tags := ["RightDeriv", "Cosh"]
}
-/

theorem DerivExprRule.tanh
  : D tanh x₀ = the (sech x₀ ^ 2)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ sinh x / cosh x) x₀
          := by congr; funext; rw [Real.tanh_eq_sinh_div_cosh]
    _  =? (D sinh x₀ * the (cosh x₀) - D cosh x₀ * the (sinh x₀))
            / the (cosh x₀ ^ 2)
          := by deriv_div
    _  =  the ((cosh x₀ * cosh x₀ - sinh x₀ * sinh x₀) / cosh x₀ ^ 2)
          := by rw [Sinh, Cosh]; expr_simp
    _  =  the (sech x₀ ^ 2)
          := by recover_form; grind [Real.cosh_sq_sub_sinh_sq x₀]

/-
theorem_info DerivExprRule.tanh {
  name := "Hyp-tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Tanh"]
}
-/

theorem LeftDerivExprRule.tanh
  : D₋ tanh x₀ = the (sech x₀ ^ 2)
:= sorry -- DerivExprRule.tanh

/-
theorem_info LeftDerivExprRule.tanh {
  name := "Hyp-tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Tanh"]
}
-/

theorem RightDerivExprRule.tanh
  : D₊ tanh x₀ = the (sech x₀ ^ 2)
:= sorry -- DerivExprRule.tanh

/-
theorem_info RightDerivExprRule.tanh {
  name := "Hyp-tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Tanh"]
}
-/

theorem Deriv.tanh
  : ∀ x, Deriv Tanh x (sech x ^ 2)
:= by
  intro x
  use_expr
  · script_exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.tanh

/-
theorem_info Deriv.tanh {
  name := "Hyp-tangent function's derivative",
  tags := ["Deriv", "Tanh"]
}
-/

theorem LeftDeriv.tanh
  : ∀ x, LeftDeriv Tanh x (sech x ^ 2)
:= (Deriv.toLeft <| Deriv.tanh ·)

/-
theorem_info LeftDeriv.tanh {
  name := "Hyp-tangent function's left derivative",
  tags := ["LeftDeriv", "Tanh"]
}
-/

theorem RightDeriv.tanh
  : ∀ x, RightDeriv Tanh x (sech x ^ 2)
:= (Deriv.toRight <| Deriv.tanh ·)

/-
theorem_info RightDeriv.tanh {
  name := "Hyp-tangent function's right derivative",
  tags := ["RightDeriv", "Tanh"]
}
-/

theorem DerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D coth x₀ = the (- csch x₀ ^ 2)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ cosh x / sinh x) x₀
          := by
            recover_form; congr; funext
            rw [Real.tanh_eq_sinh_div_cosh]
            grind
    _  =? (D cosh x₀ * the (sinh x₀) - D sinh x₀ * the (cosh x₀))
            / the (sinh x₀ ^ 2)
          := by deriv_div
    _  =  the ((sinh x₀ * sinh x₀ - cosh x₀ * cosh x₀) / sinh x₀ ^ 2)
          := script
            infer
              x₀ ≠ 0 => sinh x₀ ≠ 0
                        := Sinh_ne_zero_iff.mpr h_dom
                     => sinh x₀ ^ 2 ≠ 0
                        := pow_ne_zero 2 ?_
            rw [Cosh, Sinh]; expr_simp
    _  =  the (- csch x₀ ^ 2)
          := by recover_form; grind [Real.cosh_sq_sub_sinh_sq x₀]

/-
theorem_info DerivExprRule.coth {
  name := "Hyp-cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Coth"]
}
-/

theorem LeftDerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D₋ coth x₀ = the (- csch x₀ ^ 2)
:= sorry -- DerivExprRule.coth h_dom

/-
theorem_info LeftDerivExprRule.coth {
  name := "Hyp-cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Coth"]
}
-/

theorem RightDerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D₊ coth x₀ = the (- csch x₀ ^ 2)
:= sorry -- DerivExprRule.coth h_dom

/-
theorem_info RightDerivExprRule.coth {
  name := "Hyp-cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Coth"]
}
-/

theorem Deriv.coth
  : ∀ x ≠ 0, Deriv Coth x (- csch x ^ 2)
:= by
  intro x h_x
  use_expr
  · script_exists |x| / 2 with by positivity
    intro a h_a ha0
    simp only [mem_Nbhd] at h_a
    rcases h_a with ⟨hlo, hhi, _⟩
    rw [ha0] at hlo hhi
    script_cases_by lt_or_gt_of_ne h_x
    · rw [abs_of_neg hp] at hlo hhi
      linarith
    · rw [abs_of_pos hq] at hlo hhi
      linarith
  · apply DerivExprRule.coth h_x

/-
theorem_info Deriv.coth {
  name := "Hyp-cotangent function's derivative",
  tags := ["Deriv", "Coth"]
}
-/

theorem LeftDeriv.coth
  : ∀ x ≠ 0, LeftDeriv Coth x (- csch x ^ 2)
:= (Deriv.toLeft <| Deriv.coth · ·)

/-
theorem_info LeftDeriv.coth {
  name := "Hyp-cotangent function's left derivative",
  tags := ["LeftDeriv", "Coth"]
}
-/

theorem RightDeriv.coth
  : ∀ x ≠ 0, RightDeriv Coth x (- csch x ^ 2)
:= (Deriv.toRight <| Deriv.coth · ·)

/-
theorem_info RightDeriv.coth {
  name := "Hyp-cotangent function's right derivative",
  tags := ["RightDeriv", "Coth"]
}
-/

theorem DerivExprRule.sech
  : D sech x₀ = the (- tanh x₀ * sech x₀)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ (cosh x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D cosh x₀ / the (cosh x₀ ^ 2)
          := by deriv_inv
    _  =  the (- sinh x₀ / cosh x₀ ^ 2)
          := by rw [Cosh]; expr_simp
    _  =  the (- tanh x₀ * sech x₀)
          := by recover_form; rw [Real.tanh_eq_sinh_div_cosh]; grind

/-
theorem_info DerivExprRule.sech {
  name := "Hyp-secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sech"]
}
-/

theorem LeftDerivExprRule.sech
  : D₋ sech x₀ = the (- tanh x₀ * sech x₀)
:= sorry -- DerivExprRule.sech

/-
theorem_info LeftDerivExprRule.sech {
  name := "Hyp-secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sech"]
}
-/

theorem RightDerivExprRule.sech
  : D₊ sech x₀ = the (- tanh x₀ * sech x₀)
:= sorry -- DerivExprRule.sech

/-
theorem_info RightDerivExprRule.sech {
  name := "Hyp-secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sech"]
}
-/

theorem Deriv.sech
  : ∀ x, Deriv Sech x (- tanh x * sech x)
:= script
  intro x
  use_expr
  · exists 1 with by norm_num
    tauto_set
  · apply DerivExprRule.sech

/-
theorem_info Deriv.sech {
  name := "Hyp-secant function's derivative",
  tags := ["Deriv", "Sech"]
}
-/

theorem LeftDeriv.sech
  : ∀ x, LeftDeriv Sech x (- tanh x * sech x)
:= (Deriv.toLeft <| Deriv.sech ·)

/-
theorem_info LeftDeriv.sech {
  name := "Hyp-secant function's left derivative",
  tags := ["LeftDeriv", "Sech"]
}
-/

theorem RightDeriv.sech
  : ∀ x, RightDeriv Sech x (- tanh x * sech x)
:= (Deriv.toRight <| Deriv.sech ·)

/-
theorem_info RightDeriv.sech {
  name := "Hyp-secant function's right derivative",
  tags := ["RightDeriv", "Sech"]
}
-/

theorem DerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D csch x₀ = the (- coth x₀ * csch x₀)
:= script
  change_to =?
  calc
    _  =  D (fun x ↦ sinh x)⁻¹ x₀
          := by recover_form; congr; funext; func_apply; grind
    _  =? - D sinh x₀ / the (sinh x₀ ^ 2)
          := by deriv_inv
    _  =  the (- cosh x₀ / sinh x₀ ^ 2)
          := script
            infer
              x₀ ≠ 0 => sinh x₀ ≠ 0
                        := Sinh_ne_zero_iff.mpr h_dom
                     => sinh x₀ ^ 2 ≠ 0
                        := pow_ne_zero 2 ?_
            rw [Sinh]; expr_simp
    _  =  the (- coth x₀ * csch x₀)
          := by recover_form; rw [Real.tanh_eq_sinh_div_cosh]; grind

/-
theorem_info DerivExprRule.csch {
  name := "Hyp-cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Csch"]
}
-/

theorem LeftDerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D₋ csch x₀ = the (- coth x₀ * csch x₀)
:= sorry -- DerivExprRule.csch h_dom

/-
theorem_info LeftDerivExprRule.csch {
  name := "Hyp-cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Csch"]
}
-/

theorem RightDerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D₊ csch x₀ = the (- coth x₀ * csch x₀)
:= sorry -- DerivExprRule.csch h_dom

/-
theorem_info RightDerivExprRule.csch {
  name := "Hyp-cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Csch"]
}
-/

theorem Deriv.csch
  : ∀ x ≠ 0, Deriv Csch x (- coth x * csch x)
:= by
  intro x h_x
  use_expr
  · script_exists |x| / 2 with (by positivity); grind
  · apply DerivExprRule.csch h_x

/-
theorem_info Deriv.csch {
  name := "Hyp-cosecant function's derivative",
  tags := ["Deriv", "Csch"]
}
-/

theorem LeftDeriv.csch
  : ∀ x ≠ 0, LeftDeriv Csch x (- coth x * csch x)
:= (Deriv.toLeft <| Deriv.csch · ·)

/-
theorem_info LeftDeriv.csch {
  name := "Hyp-cosecant function's left derivative",
  tags := ["LeftDeriv", "Csch"]
}
-/

theorem RightDeriv.csch
  : ∀ x ≠ 0, RightDeriv Csch x (- coth x * csch x)
:= (Deriv.toRight <| Deriv.csch · ·)

/-
theorem_info RightDeriv.csch {
  name := "Hyp-cosecant function's right derivative",
  tags := ["RightDeriv", "Csch"]
}
-/

theorem DerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= script
  claim h_avoids : AvoidsFiniteLimit arcsin x₀
  · by {
      apply avoidsFiniteLimit_of_autoLimit h_dom
      refine ⟨min (x₀ + 1) (1 - x₀), by grind, ?_⟩
      intro x h_x heq
      apply h_x.2.2
      have h_xl : -1 ≤ x := by linarith [h_x.1, min_le_left (x₀ + 1) (1 - x₀)]
      have h_xu : x ≤ 1 := by linarith [h_x.2.1, min_le_right (x₀ + 1) (1 - x₀)]
      simpa only [Real.sin_arcsin h_xl h_xu,
        Real.sin_arcsin h_dom.1.le h_dom.2.le] using congrArg sin heq }
  change_to =?
  calc
    _  =  lim x₀ fun x ↦ ((sin (arcsin x) - sin (arcsin x₀))
            / (arcsin x - arcsin x₀))⁻¹
          := by
            have h_δ : min (x₀ + 1) (1 - x₀) > 0 := by grind
            lim_congr min (x₀ + 1) (1 - x₀)
            rw [Real.sin_arcsin (by grind) (by grind),
              Real.sin_arcsin h_dom.1.le h_dom.2.le]
            grind
    _  =? lim? (lim x₀ arcsin) fun u ↦ ((sin u - sin (arcsin x₀))
            / (u - arcsin x₀))⁻¹
          := by lim_subst using h_avoids
    _  =  lim (arcsin x₀) fun u ↦ ((sin u - sin (arcsin x₀)) / (u - arcsin x₀))⁻¹
          := by lim_cont
    _  =. (D sin (arcsin x₀))⁻¹
          := by lim_inv
    _  =  (the (cos (arcsin x₀)))⁻¹
          := by rw [Sin]
    _  =  the (1 / √(1 - x₀ ^ 2))
          := script
            infer
              0 < 1 - x₀ ^ 2 => 0 < √(1 - x₀ ^ 2)
                                := Real.sqrt_pos.mpr (by nlinarith)
                             => √(1 - x₀ ^ 2) ≠ 0
                                := ne_of_gt ?_
            rw [Real.cos_arcsin]; expr_simp; grind

/-
theorem_info DerivExprRule.arcsin {
  name := "Arc-sine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arcsin"]
}
-/

theorem LeftDerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₋ arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arcsin h_dom

/-
theorem_info LeftDerivExprRule.arcsin {
  name := "Arc-sine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arcsin"]
}
-/

theorem RightDerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₊ arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arcsin h_dom

/-
theorem_info RightDerivExprRule.arcsin {
  name := "Arc-sine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arcsin"]
}
-/

theorem Deriv.arcsin
  : ∀ x ∈ Ioo (-1) 1, Deriv Arcsin x (1 / √(1 - x ^ 2))
:= by
  intro x h_x
  use_expr
  · script_exists min (x + 1) (1 - x) with (by grind); grind
  · apply DerivExprRule.arcsin h_x

/-
theorem_info Deriv.arcsin {
  name := "Arc-sine function's derivative",
  tags := ["Deriv", "Arcsin"]
}
-/

theorem LeftDeriv.arcsin
  : ∀ x ∈ Ioo (-1) 1, LeftDeriv Arcsin x (1 / √(1 - x ^ 2))
:= (Deriv.toLeft <| Deriv.arcsin · ·)

/-
theorem_info LeftDeriv.arcsin {
  name := "Arc-sine function's left derivative",
  tags := ["LeftDeriv", "Arcsin"]
}
-/

theorem RightDeriv.arcsin
  : ∀ x ∈ Ioo (-1) 1, RightDeriv Arcsin x (1 / √(1 - x ^ 2))
:= (Deriv.toRight <| Deriv.arcsin · ·)

/-
theorem_info RightDeriv.arcsin {
  name := "Arc-sine function's right derivative",
  tags := ["RightDeriv", "Arcsin"]
}
-/

theorem DerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= script
  change_to =.
  calc
    _  =  D ((fun _ ↦ π / 2) - arcsin) x₀
          := rfl
    _  =. D (fun _ ↦ π / 2) x₀ - D arcsin x₀
          := by deriv_sub
    _  =  the 0 - the (1 / √(1 - x₀ ^ 2))
          := by rw [Const, Arcsin h_dom]
    _  =  the (-1 / √(1 - x₀ ^ 2))
          := by expr_simp; grind

/-
theorem_info DerivExprRule.arccos {
  name := "Arc-cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccos"]
}
-/

theorem LeftDerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₋ arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arccos h_dom

/-
theorem_info LeftDerivExprRule.arccos {
  name := "Arc-cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccos"]
}
-/

theorem RightDerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₊ arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arccos h_dom

/-
theorem_info RightDerivExprRule.arccos {
  name := "Arc-cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccos"]
}
-/

theorem Deriv.arccos
  : ∀ x ∈ Ioo (-1) 1, Deriv Arccos x (-1 / √(1 - x ^ 2))
:= by
  intro x h_x
  use_expr
  · script_exists min (x + 1) (1 - x) with (by grind); grind
  · apply DerivExprRule.arccos h_x

/-
theorem_info Deriv.arccos {
  name := "Arc-cosine function's derivative",
  tags := ["Deriv", "Arccos"]
}
-/

theorem LeftDeriv.arccos
  : ∀ x ∈ Ioo (-1) 1, LeftDeriv Arccos x (-1 / √(1 - x ^ 2))
:= (Deriv.toLeft <| Deriv.arccos · ·)

/-
theorem_info LeftDeriv.arccos {
  name := "Arc-cosine function's left derivative",
  tags := ["LeftDeriv", "Arccos"]
}
-/

theorem RightDeriv.arccos
  : ∀ x ∈ Ioo (-1) 1, RightDeriv Arccos x (-1 / √(1 - x ^ 2))
:= (Deriv.toRight <| Deriv.arccos · ·)

/-
theorem_info RightDeriv.arccos {
  name := "Arc-cosine function's right derivative",
  tags := ["RightDeriv", "Arccos"]
}
-/

theorem DerivExprRule.arctan
  : D arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= script
  claim h_avoids : AvoidsFiniteLimit arctan x₀
  · by {
      apply avoidsFiniteLimit_of_autoLimit (show True from trivial)
      exact ⟨1, zero_lt_one, fun _ h_x heq ↦ h_x.2.2 (Real.arctan_injective heq)⟩ }
  change_to =?
  calc
    _  =  lim x₀ fun x ↦ ((tan (arctan x) - tan (arctan x₀))
            / (arctan x - arctan x₀))⁻¹
          := by lim_congr 1; rw [Real.tan_arctan, Real.tan_arctan, inv_div]
    _  =? lim? (lim x₀ arctan) fun u ↦ ((tan u - tan (arctan x₀))
            / (u - arctan x₀))⁻¹
          := by lim_subst using h_avoids
    _  =  lim (arctan x₀) fun u ↦ ((tan u - tan (arctan x₀)) / (u - arctan x₀))⁻¹
          := by lim_cont
    _  =. (D tan (arctan x₀))⁻¹
          := by lim_inv
    _  =  (the (sec (arctan x₀) ^ 2))⁻¹
          := by rw [Tan (Real.cos_arctan_pos x₀).ne']
    _  =  (the (1 + x₀ ^ 2))⁻¹
          := by
            recover_form; rw [Real.cos_arctan]; field_simp
            rw [Real.sq_sqrt (by positivity)]
    _  =. the (1 + x₀ ^ 2)⁻¹
          := by expr_simp

/-
theorem_info DerivExprRule.arctan {
  name := "Arc-tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arctan"]
}
-/

theorem LeftDerivExprRule.arctan
  : D₋ arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= sorry -- DerivExprRule.arctan

/-
theorem_info LeftDerivExprRule.arctan {
  name := "Arc-tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arctan"]
}
-/

theorem RightDerivExprRule.arctan
  : D₊ arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= sorry -- DerivExprRule.arctan

/-
theorem_info RightDerivExprRule.arctan {
  name := "Arc-tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arctan"]
}
-/

theorem Deriv.arctan
  : ∀ x, Deriv Arctan x (1 + x ^ 2)⁻¹
:= by
  intro x
  use_expr
  · script_exists 1 with (by norm_num); tauto_set
  · apply DerivExprRule.arctan

/-
theorem_info Deriv.arctan {
  name := "Arc-tangent function's derivative",
  tags := ["Deriv", "Arctan"]
}
-/

theorem LeftDeriv.arctan
  : ∀ x, LeftDeriv Arctan x (1 + x ^ 2)⁻¹
:= (Deriv.toLeft <| Deriv.arctan ·)

/-
theorem_info LeftDeriv.arctan {
  name := "Arc-tangent function's left derivative",
  tags := ["LeftDeriv", "Arctan"]
}
-/

theorem RightDeriv.arctan
  : ∀ x, RightDeriv Arctan x (1 + x ^ 2)⁻¹
:= (Deriv.toRight <| Deriv.arctan ·)

/-
theorem_info RightDeriv.arctan {
  name := "Arc-tangent function's right derivative",
  tags := ["RightDeriv", "Arctan"]
}
-/

theorem DerivExprRule.arccot
  : D arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= script
  change_to =.
  calc
    _  =  D (fun x ↦ π / 2 - arctan x) x₀
          := rfl
    _  =. D (fun _ ↦ π / 2) x₀ - D arctan x₀
          := by deriv_sub
    _  =  the 0 - the (1 + x₀ ^ 2)⁻¹
          := by rw [Const, Arctan]
    _  =  the (-1 / (1 + x₀ ^ 2))
          := by expr_simp; grind

/-
theorem_info DerivExprRule.arccot {
  name := "Arc-cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccot"]
}
-/

theorem LeftDerivExprRule.arccot
  : D₋ arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= sorry -- DerivExprRule.arccot

/-
theorem_info LeftDerivExprRule.arccot {
  name := "Arc-cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccot"]
}
-/

theorem RightDerivExprRule.arccot
  : D₊ arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= sorry -- DerivExprRule.arccot

/-
theorem_info RightDerivExprRule.arccot {
  name := "Arc-cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccot"]
}
-/

theorem Deriv.arccot
  : ∀ x, Deriv Arccot x (-1 / (1 + x ^ 2))
:= by
  intro x
  use_expr
  · script_exists 1 with (by norm_num); tauto_set
  · apply DerivExprRule.arccot

/-
theorem_info Deriv.arccot {
  name := "Arc-cotangent function's derivative",
  tags := ["Deriv", "Arccot"]
}
-/

theorem LeftDeriv.arccot
  : ∀ x, LeftDeriv Arccot x (-1 / (1 + x ^ 2))
:= (Deriv.toLeft <| Deriv.arccot ·)

/-
theorem_info LeftDeriv.arccot {
  name := "Arc-cotangent function's left derivative",
  tags := ["LeftDeriv", "Arccot"]
}
-/

theorem RightDeriv.arccot
  : ∀ x, RightDeriv Arccot x (-1 / (1 + x ^ 2))
:= (Deriv.toRight <| Deriv.arccot ·)

/-
theorem_info RightDeriv.arccot {
  name := "Arc-cotangent function's right derivative",
  tags := ["RightDeriv", "Arccot"]
}
-/

theorem DerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= script
  claim h_x0 : x₀ ≠ 0
  · grind
  claim h_reciprocal : -1 < x₀⁻¹ ∧ x₀⁻¹ < 1
  · cases_by h_dom
    · split_and
      · by {
          have hpos : 0 < -x₀ := by linarith
          have hlt : (-x₀)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr (by linarith)
          rw [inv_neg] at hlt
          linarith }
      · calc
          x₀⁻¹  < 0
                  := inv_lt_zero'.mpr (by linarith)
          _     < 1
                  := by norm_num
    · split_and
      · calc
          x₀⁻¹  > 0
                  := by positivity
          _     > -1
                  := by norm_num
      · apply (inv_lt_one₀ (by linarith)).mpr hq
  claim h_deriv_reciprocal : D (fun x ↦ x⁻¹) x₀ = the (-1 / x₀ ^ 2)
  · change_to =?
    calc
      _  =? - D (·) x₀ / the (x₀ ^ 2)
            := by deriv_inv
      _  =  the (-1 / x₀ ^ 2)
            := by rw [Ident]; expr_simp
  change_to =?
  calc
    _  =? D arccos (x₀⁻¹) * D (fun x ↦ x⁻¹) x₀
          := by deriv_comp
    _  =  the (-1 / √(1 - (x₀⁻¹) ^ 2)) * the (-1 / x₀ ^ 2)
          := by rw [Arccos h_reciprocal, h_deriv_reciprocal]
    _  =  the (-|x₀| / √(x₀ ^ 2 - 1)) * the (-1 / x₀ ^ 2)
          := script
            claim h_x2 : x₀ ^ 2 - 1 ≥ 0
            · cases_by h_dom
              · nlinarith
              · nlinarith
            claim h_eq : 1 - (x₀⁻¹) ^ 2 = (x₀ ^ 2 - 1) / x₀ ^ 2
            · grind
            rw [h_eq, Real.sqrt_div h_x2, Real.sqrt_sq_eq_abs]
            grind
    _  =  the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
          := by expr_simp; grind

/-
theorem_info DerivExprRule.arcsec {
  name := "Arc-secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arcsec"]
}
-/

theorem LeftDerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₋ arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arcsec h_dom

/-
theorem_info LeftDerivExprRule.arcsec {
  name := "Arc-secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arcsec"]
}
-/

theorem RightDerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₊ arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arcsec h_dom

/-
theorem_info RightDerivExprRule.arcsec {
  name := "Arc-secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arcsec"]
}
-/

theorem Deriv.arcsec
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, Deriv Arcsec x (1 / (|x| * √(x ^ 2 - 1)))
:= by
  intro x h_x
  use_expr
  · script_cases_by h_x
    · script_exists (-x - 1) / 2 with (by grind); grind
    · script_exists (x - 1) / 2 with (by grind); grind
  · apply DerivExprRule.arcsec h_x

/-
theorem_info Deriv.arcsec {
  name := "Arc-secant function's derivative",
  tags := ["Deriv", "Arcsec"]
}
-/

theorem LeftDeriv.arcsec
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, LeftDeriv Arcsec x (1 / (|x| * √(x ^ 2 - 1)))
:= (Deriv.toLeft <| Deriv.arcsec · ·)

/-
theorem_info LeftDeriv.arcsec {
  name := "Arc-secant function's left derivative",
  tags := ["LeftDeriv", "Arcsec"]
}
-/

theorem RightDeriv.arcsec
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, RightDeriv Arcsec x (1 / (|x| * √(x ^ 2 - 1)))
:= (Deriv.toRight <| Deriv.arcsec · ·)

/-
theorem_info RightDeriv.arcsec {
  name := "Arc-secant function's right derivative",
  tags := ["RightDeriv", "Arcsec"]
}
-/

theorem DerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= script
  change_to =.
  calc
    _  =  D ((fun _ ↦ π / 2) - arcsec) x₀
          := by
              congr; funext x
              change arcsin x⁻¹ = π / 2 - (π / 2 - arcsin x⁻¹); grind
    _  =. D (fun x ↦ π / 2) x₀ - D arcsec x₀
          := by deriv_sub
    _  =  the 0 - the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
          := by rw [Const, Arcsec h_dom]
    _  =  the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
          := by expr_simp; grind

/-
theorem_info DerivExprRule.arccsc {
  name := "Arc-cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccsc"]
}
-/

theorem LeftDerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₋ arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arccsc h_dom

/-
theorem_info LeftDerivExprRule.arccsc {
  name := "Arc-cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccsc"]
}
-/

theorem RightDerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₊ arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arccsc h_dom

/-
theorem_info RightDerivExprRule.arccsc {
  name := "Arc-cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccsc"]
}
-/

theorem Deriv.arccsc
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, Deriv Arccsc x (-1 / (|x| * √(x ^ 2 - 1)))
:= script
  intro x h_x
  use_expr
  · cases_by h_x
    · exists (-x - 1) / 2 with (by grind); grind
    · exists (x - 1) / 2 with (by grind); grind
  · apply DerivExprRule.arccsc h_x

/-
theorem_info Deriv.arccsc {
  name := "Arc-cosecant function's derivative",
  tags := ["Deriv", "Arccsc"]
}
-/

theorem LeftDeriv.arccsc
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, LeftDeriv Arccsc x (-1 / (|x| * √(x ^ 2 - 1)))
:= (Deriv.toLeft <| Deriv.arccsc · ·)

/-
theorem_info LeftDeriv.arccsc {
  name := "Arc-cosecant function's left derivative",
  tags := ["LeftDeriv", "Arccsc"]
}
-/

theorem RightDeriv.arccsc
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, RightDeriv Arccsc x (-1 / (|x| * √(x ^ 2 - 1)))
:= (Deriv.toRight <| Deriv.arccsc · ·)

/-
theorem_info RightDeriv.arccsc {
  name := "Arc-cosecant function's right derivative",
  tags := ["RightDeriv", "Arccsc"]
}
-/
-/

end
