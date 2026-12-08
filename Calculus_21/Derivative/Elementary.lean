/-
    «Calculus_21».Derivative.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Tactics.Rules
import «Calculus_21».Limit.Tactics.Equiv
import «Calculus_21».Limit.Tactics.Subst


namespace Calculus_21

/-! # Elementary Functions' Derivatives -/

section
variable {x₀ : ℝ}

theorem DerivExprRule.const {C : ℝ}
  : D (rfun x ↦ C) x₀ = the 0
:= script
  calc
    D (rfun x ↦ C) x₀  =  lim x₀ (rfun x ↦ (C - C) / (x - x₀))
                          := rfl
    _                  =  lim x₀ (rfun x ↦ 0)
                           := by lim_congr 1; sorry
    _                  =  the 0
                          := by lim_cont

/-
theorem_info DerivExprRule.const {
  name := "Constant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Constant"]
}
-/

#page theorem LeftDerivExprRule.const {C : ℝ}
  : D₋ (rfun x ↦ C) x₀ = the 0
:= sorry

/-
theorem_info LeftDerivExprRule.const {
  name := "Constant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Constant"]
}
-/

#page theorem RightDerivExprRule.const {C : ℝ}
  : D₊ (rfun x ↦ C) x₀ = the 0
:= sorry

/-
theorem_info RightDerivExprRule.const {
  name := "Constant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Constant"]
}
-/

theorem DerivExprRule.ident
  : D (rfun x ↦ x) x₀ = the 1
:= script
  calc
    D (rfun x ↦ x) x₀  = lim x₀ (rfun x ↦ (x - x₀) / (x - x₀))
                        := rfl
    _                 = lim x₀ (rfun x ↦ 1)
                        := by lim_congr 1; sorry
    _                 = the 1
                        := by lim_cont

/-
theorem_info DerivExprRule.ident {
  name := "Identity function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Identity"]
}
-/

#page theorem LeftDerivExprRule.ident
  : D₋ (rfun x ↦ x) x₀ = the 1
:= sorry

/-
theorem_info LeftDerivExprRule.ident {
  name := "Identity function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Identity"]
}
-/

#page theorem RightDerivExprRule.ident
  : D₊ (rfun x ↦ x) x₀ = the 1
:= sorry

/-
theorem_info RightDerivExprRule.ident {
  name := "Identity function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Identity"]
}
-/

theorem DerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D (rfun x ↦ Real'.abs x) x₀ = the (x₀ / |x₀|)
:= script
  cases_by lt_or_gt_of_ne h_x₀
  | left => calc
      D (rfun x ↦ Real'.abs x) x₀  = lim x₀ (rfun x ↦ -1)
                            := by lim_congr -x₀; sorry
      _                   = the (-1)
                            := by lim_cont
      _                   = the (x₀ / |x₀|)
                            := by congr; sorry -- grind
  | right => calc
      D (rfun x ↦ Real'.abs x) x₀  = lim x₀ (rfun x ↦ 1)
                            := by lim_congr x₀; sorry
      _                   = the 1
                            := by lim_cont
      _                   = the (x₀ / |x₀|)
                            := by congr; sorry -- grind

/-
theorem_info DerivExprRule.abs {
  name := "Absolute value function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Abs"]
}
-/

#page theorem LeftDerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D₋ (rfun x ↦ Real'.abs x) x₀ = the (x₀ / |x₀|)
:= sorry

/-
theorem_info LeftDerivExprRule.abs {
  name := "Absolute value function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Abs"]
}
-/

#page theorem RightDerivExprRule.abs
    (h_x₀ : x₀ ≠ 0)
  : D₊ (rfun x ↦ Real'.abs x) x₀ = the (x₀ / |x₀|)
:= sorry

/-
theorem_info RightDerivExprRule.abs {
  name := "Absolute value function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Abs"]
}
-/

#page theorem DerivExprRule.sqrt
    (h_x₀ : x₀ > 0)
  : D (rfun x ↦ Real'.sqrt x) x₀ = the (2 * √x₀)⁻¹
:= script
  calc
    D (rfun x ↦ Real'.sqrt x) x₀ = lim x₀ (rfun x ↦ (Real'.sqrt x - Real'.sqrt x₀) / (x - x₀))
                        := rfl
    _                 = lim x₀ (rfun x ↦ 1 / (Real'.sqrt x + Real'.sqrt x₀))
                        := by lim_congr x₀; sorry -- grind
    _                 = the (√x₀ + √x₀)⁻¹
                        := by sorry -- lim_cont
    _                 = the (2 * √x₀)⁻¹
                        := by grind

/-
theorem_info DerivExprRule.sqrt {
  name := "Square root function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sqrt"]
}
-/

#page theorem LeftDerivExprRule.sqrt
    (h_dom : x₀ > 0)
  : D₋ (fun x ↦ √x) x₀ = the (2 * √x₀)⁻¹
:= sorry -- DerivExprRule.sqrt h_dom

/-
theorem_info LeftDerivExprRule.sqrt {
  name := "Square root function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sqrt"]
}
-/

#page theorem RightDerivExprRule.sqrt
    (h_dom : x₀ > 0)
  : D₊ (fun x ↦ √x) x₀ = the (2 * √x₀)⁻¹
:= sorry -- DerivExprRule.sqrt h_dom

/-
theorem_info RightDerivExprRule.sqrt {
  name := "Square root function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sqrt"]
}
-/

/-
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
-/

theorem DerivExprRule.exp
  : D (rfun x ↦ exp1 ^ x) x₀ = the (exp1 ^ x₀)
:= script
  change_to =.
  calc
    D (rfun x ↦ exp1 ^ x) x₀
       =  lim x₀ (rfun x ↦ (exp1 ^ x - exp1 ^ (x₀ : ℝ')) / (x - x₀))
          := sorry -- rfl
    _  =  lim x₀ (rfun x ↦ exp1 ^ (x₀ : ℝ') * ((exp1 ^ (x - x₀) - 1) / (x - x₀)))
          := by lim_congr 1; sorry -- rw [mul_div_assoc', mul_sub, ← Real.exp_add]; grind
    _  =. the (exp1 ^ x₀) * (lim x₀ (rfun x ↦ (exp1 ^ (x - x₀) - 1) / (x - x₀)))
          := by sorry -- lim_smul
    _  =  the (exp1 ^ x₀) * (lim x₀ (rfun x ↦ (x - x₀) / (x - x₀)))
          := by sorry -- lim_equiv
    _  =  the (exp1 ^ x₀) * (lim x₀ (rfun x ↦ 1))
          := by sorry -- lim_congr 1; grind
    _  =  the (exp1 ^ x₀)
          := by lim_cont

/-
theorem_info DerivExprRule.exp {
  name := "Natural exponential function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Exp"]
}
-/

theorem LeftDerivExprRule.exp
  : D₋ (rfun x ↦ exp1 ^ x) x₀ = the (exp1 ^ x₀)
:= sorry -- DerivExprRule.exp

/-
theorem_info LeftDerivExprRule.exp {
  name := "Natural exponential function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Exp"]
}
-/

theorem RightDerivExprRule.exp
  : D₊ (rfun x ↦ exp1 ^ x) x₀ = the (exp1 ^ x₀)
:= sorry -- DerivExprRule.exp

/-
theorem_info RightDerivExprRule.exp {
  name := "Natural exponential function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Exp"]
}
-/

#page theorem DerivExprRule.expow {a : ℝ}
    (h_dom : a > 0)
  : D (rfun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= script
  change_to =?
  calc
    _  =  D (rfun x ↦ exp1 ^ (Real'.log a * x)) x₀
          := by congr; funext; sorry -- rw [Real.rpow_def_of_pos h_dom]
    _  =? D (rfun x ↦ exp1 ^ x) (Real.log a * x₀) * D (fun x ↦ Real.log a * x) x₀
          := by sorry -- deriv_comp
    _  =. D (rfun x ↦ exp1 ^ x) (Real.log a * x₀) * (the (Real.log a) * D (fun x ↦ x) x₀)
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
  : D₋ (rfun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= sorry -- DerivExprRule.expow h_dom

/-
theorem_info LeftDerivExprRule.expow {
  name := "Exponential function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Expow"]
}
-/

theorem RightDerivExprRule.expow {a : ℝ}
    (h_dom : a > 0)
  : D₊ (rfun x ↦ a ^ x) x₀ = the (Real.log a * a ^ x₀)
:= sorry -- DerivExprRule.expow h_dom

/-
theorem_info RightDerivExprRule.expow {
  name := "Exponential function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Expow"]
}
-/

theorem DerivExprRule.log
    (h_dom : x₀ > 0)
  : D (rfun x ↦ Real'.log x) x₀ = the x₀⁻¹
:= sorry/-script
  change_to =?
  calc
    _  =  lim x₀ (rfun x ↦ (Real'.log x - Real'.log ↑x₀) / (x - x₀))
          := rfl
    _  =  lim x₀ (rfun x ↦ Real'.log (1 + (x - x₀) / x₀) / (x - x₀))
          := by
            lim_congr' x₀ / 2
            rw [← Real.log_div (by linarith) h_dom.ne']; grind
    _  =? lim? (lim x₀ fun x ↦ x - x₀) fun u ↦ Real.log (1 + u / x₀) / u
          := by sorry -- lim_subst
    _  =  lim 0 (fun u ↦ Real.log (1 + u / x₀) / u)
          := by sorry -- lim_cont; norm_num [UniversalLimitExpr]
    _  =  lim 0 (fun u ↦ x₀⁻¹ * Real.log (1 + u / x₀) / (u / x₀))
          := by lim_congr 1; grind
    _  =  lim 0 (fun u ↦ x₀⁻¹ * (u / x₀) / (u / x₀))
          := by sorry -- lim_equiv
    _  =  lim 0 fun u ↦ x₀⁻¹
          := by lim_congr 1; grind
    _  =  the x₀⁻¹
          := by lim_cont-/

/-
theorem_info DerivExprRule.log {
  name := "Natural logarithm function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Ln"]
}
-/

theorem LeftDerivExprRule.log
    (h_dom : x₀ > 0)
  : D₋ (fun x ↦ Real.log x) x₀ = the x₀⁻¹
:= sorry -- DerivExprRule.log h_dom

/-
theorem_info LeftDerivExprRule.log {
  name := "Natural logarithm function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Ln"]
}
-/

theorem RightDerivExprRule.log
    (h_dom : x₀ > 0)
  : D₊ (fun x ↦ Real.log x) x₀ = the x₀⁻¹
:= sorry -- DerivExprRule.log h_dom

/-
theorem_info RightDerivExprRule.log {
  name := "Natural logarithm function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Ln"]
}
-/

theorem DerivExprRule.logb {a : ℝ}
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D (Logb a) x₀ = the (Real.log a * x₀)⁻¹
:= script
  change_to =.
  calc
    _  =  D (rfun x ↦ (Real.log a)⁻¹ * Real'.log x) x₀
          := by sorry -- grind
    _  =. the (Real.log a)⁻¹ * D (Logb a) x₀
          := by sorry -- deriv_smul
    _  =. the (Real.log a)⁻¹ * the x₀⁻¹
          := by sorry -- rw [Ln h_dom.1]
    _  =  the (Real.log a * x₀)⁻¹
          := by expr_simp; grind

/-
theorem_info DerivExprRule.Log {
  name := "Logarithm function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Log"]
}
-/

theorem LeftDerivExprRule.logb {a : ℝ}
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D₋ (Logb a) x₀ = the (Real.log a * x₀)⁻¹
:= sorry -- DerivExprRule.Log h_dom

/-
theorem_info LeftDerivExprRule.Log {
  name := "Logarithm function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Log"]
}
-/

theorem RightDerivExprRule.logb {a : ℝ}
    (h_dom : x₀ > 0 ∧ a > 0 ∧ a ≠ 1)
  : D₊ (Logb a) x₀ = the (Real.log a * x₀)⁻¹
:= sorry -- DerivExprRule.Log h_dom

/-
theorem_info RightDerivExprRule.Log {
  name := "Logarithm function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Log"]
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
-/

theorem DerivExprRule.sin
  : D (rfun x ↦ Real'.sin x) x₀ = the (Real.cos x₀)
:= script
  change_to =.
  calc
    D (fun x ↦ Real.sin x) x₀
       =  lim x₀ (rfun x ↦ (Real'.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * Real'.cos ((x + x₀) / 2))
          := by lim_congr 1; sorry -- rw [Real.sin_sub_sin]; grind
    _  =. lim x₀ (rfun x ↦ Real'.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (rfun x ↦ Real'.cos ((x + x₀) / 2))
          := by sorry -- lim_mul
    _  =  lim x₀ (rfun x ↦ ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (rfun x ↦ Real'.cos ((x + x₀) / 2))
          := sorry -- by lim_equiv
    _  =  lim x₀ (rfun x ↦ 1) * lim x₀ (rfun x ↦ Real'.cos ((x + x₀) / 2))
          := sorry -- by lim_congr 1; grind
    _  =  the (Real.cos x₀)
          := sorry -- by lim_cont

/-
theorem_info DerivExprRule.sin {
  name := "Sine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sin"]
}
-/

theorem LeftDerivExprRule.sin
  : D₋ (fun x ↦ Real.sin x) x₀ = the (Real.cos x₀)
:= sorry -- DerivExprRule.sin

/-
theorem_info LeftDerivExprRule.sin {
  name := "Sine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sin"]
}
-/

theorem RightDerivExprRule.sin
  : D₊ (fun x ↦ Real.sin x) x₀ = the (Real.cos x₀)
:= sorry -- DerivExprRule.sin

/-
theorem_info RightDerivExprRule.sin {
  name := "Sine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sin"]
}
-/

theorem DerivExprRule.cos
  : D (rfun x ↦ Real'.cos x) x₀ = the (- Real.sin x₀)
:= script
  change_to =.
  calc
    D (rfun x ↦ Real'.cos x) x₀
       =  lim x₀ (rfun x ↦ (Real'.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * (- Real'.sin ((x + x₀) / 2)))
          := by sorry -- lim_congr 1; rw [Real'.cos_sub_cos]; grind
    _  =. lim x₀ (rfun x ↦ Real'.sin ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (rfun x ↦ - Real'.sin ((x + x₀) / 2))
          := by sorry -- lim_mul
    _  =  lim x₀ (rfun x ↦ ((x - x₀) / 2) / ((x - x₀) / 2))
            * lim x₀ (rfun x ↦ - Real'.sin ((x + x₀) / 2))
          := by sorry -- lim_equiv
    _  =  lim x₀ (rfun x ↦ 1) * lim x₀ (rfun x ↦ - Real'.sin ((x + x₀) / 2))
          := by  lim_congr 1; sorry -- grind
    _  =  the (- Real.sin x₀)
          := by sorry -- lim_cont

/-
theorem_info DerivExprRule.cos {
  name := "Cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cos"]
}
-/

theorem LeftDerivExprRule.cos
  : D₋ (fun x ↦ Real.cos x) x₀ = the (- Real.sin x₀)
:= sorry -- DerivExprRule.cos

/-
theorem_info LeftDerivExprRule.cos {
  name := "Cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cos"]
}
-/

theorem RightDerivExprRule.cos
  : D₊ (fun x ↦ Real.cos x) x₀ = the (- Real.sin x₀)
:= sorry -- DerivExprRule.cos

/-
theorem_info RightDerivExprRule.cos {
  name := "Cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cos"]
}
-/

theorem DerivExprRule.tan
    (h_dom : Real'.cos_ne0 x₀)
  : D Tan x₀ = the (Real.sec x₀ ^ 2)
:= sorry/-script
  change_to =?
  calc
    _  =  D (rfun x ↦ Real'.sin x / Real'.cos x) x₀
          := by congr; funext; rw [Real.tan_eq_sin_div_cos]
    _  =? (D Sin x₀ * the (Real.cos x₀) - D Cos x₀ * the (Real.sin x₀))
            / the (Real.cos x₀ ^ 2)
          := by deriv_div
    _  =  the ((Real.cos x₀ * Real.cos x₀ - (- Real.sin x₀) * Real.sin x₀) / Real.cos x₀ ^ 2)
          := by rw [Sin, Cos]; expr_simp
    _  =  the (Real.sec x₀ ^ 2)
          := by recover_form; grind [Real.sin_sq_add_cos_sq x₀]-/

/-
theorem_info DerivExprRule.tan {
  name := "Tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Tan"]
}
-/

theorem LeftDerivExprRule.tan
    (h_dom : Real'.cos_ne0 x₀)
  : D₋ Tan x₀ = the (Real.sec x₀ ^ 2)
:= sorry -- DerivExprRule.tan h_dom

/-
theorem_info LeftDerivExprRule.tan {
  name := "Tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Tan"]
}
-/

theorem RightDerivExprRule.tan
    (h_dom : Real'.cos_ne0 x₀)
  : D₊ Tan x₀ = the (Real.sec x₀ ^ 2)
:= sorry -- DerivExprRule.tan h_dom

/-
theorem_info RightDerivExprRule.tan {
  name := "Tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Tan"]
}
-/

theorem DerivExprRule.cot
    (h_dom : Real'.sin_ne0 x₀)
  : D Cot x₀ = the (- Real.csc x₀ ^ 2)
:= sorry/-script
  change_to =?
  calc
    _  =  D (rfun x ↦ Real'.cos x / Real'.sin x) x₀
          := by congr; funext; rw [Real.cot_eq_cos_div_sin]
    _  =? (D Cos x₀ * the (Real.sin x₀) - D Sin x₀ * the (Real.cos x₀))
            / the (Real.sin x₀ ^ 2)
          := by deriv_div
    _  =  the (((- Real.sin x₀) * Real.sin x₀ - Real.cos x₀ * Real.cos x₀) / Real.sin x₀ ^ 2)
          := by rw [Cos, Sin]; expr_simp
    _  =  the (- Real.csc x₀ ^ 2)
          := by recover_form; grind [Real.sin_sq_add_cos_sq x₀]-/

/-
theorem_info DerivExprRule.cot {
  name := "Cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cot"]
}
-/

theorem LeftDerivExprRule.cot
    (h_dom : Real'.sin_ne0 x₀)
  : D₋ Cot x₀ = the (- Real.csc x₀ ^ 2)
:= sorry -- DerivExprRule.cot h_dom

/-
theorem_info LeftDerivExprRule.cot {
  name := "Cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cot"]
}
-/

theorem RightDerivExprRule.cot
    (h_dom : Real'.sin_ne0 x₀)
  : D₊ Cot x₀ = the (- Real.csc x₀ ^ 2)
:= sorry -- DerivExprRule.cot h_dom

/-
theorem_info RightDerivExprRule.cot {
  name := "Cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cot"]
}
-/

theorem DerivExprRule.sec
    (h_dom : Real'.cos_ne0 x₀)
  : D Sec x₀ = the (Real.tan x₀ * Real.sec x₀)
:= sorry/-script
  change_to =?
  calc
    _  =  D (rfun x ↦ (Real'.cos x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D Cos x₀ / the (Real.cos x₀ ^ 2)
          := by deriv_inv
    _  =  the (- (- Real.sin x₀) / Real.cos x₀ ^ 2)
          := by rw [Cos]; expr_simp
    _  =  the (Real.tan x₀ * Real.sec x₀)
          := by recover_form; rw [Real.tan_eq_sin_div_cos]; grind-/

/-
theorem_info DerivExprRule.sec {
  name := "Secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sec"]
}
-/

theorem LeftDerivExprRule.sec
    (h_dom : Real'.cos_ne0 x₀)
  : D₋ Sec x₀ = the (Real.tan x₀ * Real.sec x₀)
:= sorry -- DerivExprRule.sec h_dom

/-
theorem_info LeftDerivExprRule.sec {
  name := "Secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sec"]
}
-/

theorem RightDerivExprRule.sec
    (h_dom : Real'.cos_ne0 x₀)
  : D₊ Sec x₀ = the (Real.tan x₀ * Real.sec x₀)
:= sorry -- DerivExprRule.sec h_dom

/-
theorem_info RightDerivExprRule.sec {
  name := "Secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sec"]
}
-/

theorem DerivExprRule.csc
    (h_dom : Real'.sin_ne0 x₀)
  : D Csc x₀ = the (- Real.cot x₀ * Real.csc x₀)
:= sorry/-script
  change_to =?
  calc
    _  =  D (rfun x ↦ (Real'.sin x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D Sin x₀ / the (Real.sin x₀ ^ 2)
          := by deriv_inv
    _  =  the (- Real.cos x₀ / Real.sin x₀ ^ 2)
          := by rw [Sin]; expr_simp
    _  =  the (- Real.cot x₀ * Real.csc x₀)
          := by recover_form; rw [Real.cot_eq_cos_div_sin]; grind-/

/-
theorem_info DerivExprRule.csc {
  name := "Cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Csc"]
}
-/

theorem LeftDerivExprRule.csc
    (h_dom : Real'.sin_ne0 x₀)
  : D₋ Csc x₀ = the (- Real.cot x₀ * Real.csc x₀)
:= sorry -- DerivExprRule.csc h_dom

/-
theorem_info LeftDerivExprRule.csc {
  name := "Cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Csc"]
}
-/

theorem RightDerivExprRule.csc
    (h_dom : Real'.sin_ne0 x₀)
  : D₊ Csc x₀ = the (- Real.cot x₀ * Real.csc x₀)
:= sorry -- DerivExprRule.csc h_dom

/-
theorem_info RightDerivExprRule.csc {
  name := "Cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Csc"]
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
-/

theorem DerivExprRule.cosh
  : D Cosh x₀ = the (Real.sinh x₀)
:= sorry/-script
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
    _  =  the (Real.sinh x₀)
          := by rw [Exp, h_deriv_expneg]; expr_simp; rw [Real.sinh_eq]; grind-/

/-
theorem_info DerivExprRule.cosh {
  name := "Hyp-cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Cosh"]
}
-/

theorem LeftDerivExprRule.cosh
  : D₋ Cosh x₀ = the (Real.sinh x₀)
:= sorry -- DerivExprRule.cosh

/-
theorem_info LeftDerivExprRule.cosh {
  name := "Hyp-cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Cosh"]
}
-/

theorem RightDerivExprRule.cosh
  : D₊ Cosh x₀ = the (Real.sinh x₀)
:= sorry -- DerivExprRule.cosh

/-
theorem_info RightDerivExprRule.cosh {
  name := "Hyp-cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Cosh"]
}
-/

theorem DerivExprRule.tanh
  : D Tanh x₀ = the (Real.sech x₀ ^ 2)
:= sorry/-script
  change_to =?
  calc
    _  =  D (fun x ↦ sinh x / cosh x) x₀
          := by congr; funext; rw [Real.tanh_eq_sinh_div_cosh]
    _  =? (D sinh x₀ * the (cosh x₀) - D cosh x₀ * the (sinh x₀))
            / the (cosh x₀ ^ 2)
          := by deriv_div
    _  =  the ((cosh x₀ * cosh x₀ - sinh x₀ * sinh x₀) / cosh x₀ ^ 2)
          := by rw [Sinh, Cosh]; expr_simp
    _  =  the (Real.sech x₀ ^ 2)
          := by recover_form; grind [Real.cosh_sq_sub_sinh_sq x₀]-/

/-
theorem_info DerivExprRule.tanh {
  name := "Hyp-tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Tanh"]
}
-/

theorem LeftDerivExprRule.tanh
  : D₋ Tanh x₀ = the (Real.sech x₀ ^ 2)
:= sorry -- DerivExprRule.tanh

/-
theorem_info LeftDerivExprRule.tanh {
  name := "Hyp-tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Tanh"]
}
-/

theorem RightDerivExprRule.tanh
  : D₊ Tanh x₀ = the (Real.sech x₀ ^ 2)
:= sorry -- DerivExprRule.tanh

/-
theorem_info RightDerivExprRule.tanh {
  name := "Hyp-tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Tanh"]
}
-/

theorem DerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D Coth x₀ = the (- Real.csch x₀ ^ 2)
:= sorry/-script
  change_to =?
  calc
    _  =  D (fun x ↦ Real.cosh x / Real.sinh x) x₀
          := by
            recover_form; congr; funext
            rw [Real.tanh_eq_sinh_div_cosh]
            grind
    _  =? (D Real.cosh x₀ * the (Real.sinh x₀) - D Real.sinh x₀ * the (Real.cosh x₀))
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
          := by recover_form; grind [Real.cosh_sq_sub_sinh_sq x₀]-/

/-
theorem_info DerivExprRule.coth {
  name := "Hyp-cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Coth"]
}
-/

theorem LeftDerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D₋ Coth x₀ = the (- Real.csch x₀ ^ 2)
:= sorry -- DerivExprRule.coth h_dom

/-
theorem_info LeftDerivExprRule.coth {
  name := "Hyp-cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Coth"]
}
-/

theorem RightDerivExprRule.coth
    (h_dom : x₀ ≠ 0)
  : D₊ Coth x₀ = the (- Real.csch x₀ ^ 2)
:= sorry -- DerivExprRule.coth h_dom

/-
theorem_info RightDerivExprRule.coth {
  name := "Hyp-cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Coth"]
}
-/

theorem DerivExprRule.sech
  : D Sech x₀ = the (- Real.tanh x₀ * Real.sech x₀)
:= sorry/-script
  change_to =?
  calc
    _  =  D (fun x ↦ (Real.cosh x)⁻¹) x₀
          := by recover_form; congr; funext; grind
    _  =? - D Cosh x₀ / the (Real.cosh x₀ ^ 2)
          := by deriv_inv
    _  =  the (- Real.sinh x₀ / Real.cosh x₀ ^ 2)
          := by rw [Cosh]; expr_simp
    _  =  the (- Real.tanh x₀ * Real.sech x₀)
          := by recover_form; rw [Real.tanh_eq_sinh_div_cosh]; grind-/

/-
theorem_info DerivExprRule.sech {
  name := "Hyp-secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Sech"]
}
-/

theorem LeftDerivExprRule.sech
  : D₋ Sech x₀ = the (- Real.tanh x₀ * Real.sech x₀)
:= sorry -- DerivExprRule.sech

/-
theorem_info LeftDerivExprRule.sech {
  name := "Hyp-secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Sech"]
}
-/

theorem RightDerivExprRule.sech
  : D₊ Sech x₀ = the (- Real.tanh x₀ * Real.sech x₀)
:= sorry -- DerivExprRule.sech

/-
theorem_info RightDerivExprRule.sech {
  name := "Hyp-secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Sech"]
}
-/

theorem DerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D Csch x₀ = the (- Real.coth x₀ * Real.csch x₀)
:= sorry/-script
  change_to =?
  calc
    _  =  D (fun x ↦ Real.sinh x)⁻¹ x₀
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
          := by recover_form; rw [Real.tanh_eq_sinh_div_cosh]; grind-/

/-
theorem_info DerivExprRule.csch {
  name := "Hyp-cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Csch"]
}
-/

theorem LeftDerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D₋ Csch x₀ = the (- Real.coth x₀ * Real.csch x₀)
:= sorry -- DerivExprRule.csch h_dom

/-
theorem_info LeftDerivExprRule.csch {
  name := "Hyp-cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Csch"]
}
-/

theorem RightDerivExprRule.csch
    (h_dom : x₀ ≠ 0)
  : D₊ Csch x₀ = the (- Real.coth x₀ * Real.csch x₀)
:= sorry -- DerivExprRule.csch h_dom

/-
theorem_info RightDerivExprRule.csch {
  name := "Hyp-cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Csch"]
}
-/

theorem DerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D Arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= sorry/-script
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
            rw [Real.cos_arcsin]; expr_simp; grind-/

/-
theorem_info DerivExprRule.arcsin {
  name := "Arc-sine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arcsin"]
}
-/

theorem LeftDerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₋ Arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arcsin h_dom

/-
theorem_info LeftDerivExprRule.arcsin {
  name := "Arc-sine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arcsin"]
}
-/

theorem RightDerivExprRule.arcsin
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₊ Arcsin x₀ = the (1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arcsin h_dom

/-
theorem_info RightDerivExprRule.arcsin {
  name := "Arc-sine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arcsin"]
}
-/

theorem DerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D Arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= sorry

/-
theorem_info DerivExprRule.arccos {
  name := "Arc-cosine function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccos"]
}
-/

theorem LeftDerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₋ Arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arccos h_dom

/-
theorem_info LeftDerivExprRule.arccos {
  name := "Arc-cosine function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccos"]
}
-/

theorem RightDerivExprRule.arccos
    (h_dom : x₀ > -1 ∧ x₀ < 1)
  : D₊ Arccos x₀ = the (-1 / √(1 - x₀ ^ 2))
:= sorry -- DerivExprRule.arccos h_dom

/-
theorem_info RightDerivExprRule.arccos {
  name := "Arc-cosine function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccos"]
}
-/

theorem DerivExprRule.arctan
  : D Arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= sorry

/-
theorem_info DerivExprRule.arctan {
  name := "Arc-tangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arctan"]
}
-/

theorem LeftDerivExprRule.arctan
  : D₋ Arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= sorry -- DerivExprRule.arctan

/-
theorem_info LeftDerivExprRule.arctan {
  name := "Arc-tangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arctan"]
}
-/

theorem RightDerivExprRule.arctan
  : D₊ Arctan x₀ = the (1 + x₀ ^ 2)⁻¹
:= sorry -- DerivExprRule.arctan

/-
theorem_info RightDerivExprRule.arctan {
  name := "Arc-tangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arctan"]
}
-/

theorem DerivExprRule.arccot
  : D Arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= sorry

/-
theorem_info DerivExprRule.arccot {
  name := "Arc-cotangent function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccot"]
}
-/

theorem LeftDerivExprRule.arccot
  : D₋ Arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= sorry -- DerivExprRule.arccot

/-
theorem_info LeftDerivExprRule.arccot {
  name := "Arc-cotangent function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccot"]
}
-/

theorem RightDerivExprRule.arccot
  : D₊ Arccot x₀ = the (-1 / (1 + x₀ ^ 2))
:= sorry -- DerivExprRule.arccot

/-
theorem_info RightDerivExprRule.arccot {
  name := "Arc-cotangent function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccot"]
}
-/

theorem DerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D Arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

/-
theorem_info DerivExprRule.arcsec {
  name := "Arc-secant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arcsec"]
}
-/

theorem LeftDerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₋ Arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arcsec h_dom

/-
theorem_info LeftDerivExprRule.arcsec {
  name := "Arc-secant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arcsec"]
}
-/

theorem RightDerivExprRule.arcsec
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₊ Arcsec x₀ = the (1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arcsec h_dom

/-
theorem_info RightDerivExprRule.arcsec {
  name := "Arc-secant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arcsec"]
}
-/

theorem DerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D Arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

/-
theorem_info DerivExprRule.arccsc {
  name := "Arc-cosecant function's derivative (expression)",
  tags := ["_ExprRule_", "DerivExpr", "Arccsc"]
}
-/

theorem LeftDerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₋ Arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arccsc h_dom

/-
theorem_info LeftDerivExprRule.arccsc {
  name := "Arc-cosecant function's left derivative (expression)",
  tags := ["_ExprRule_", "LeftDerivExpr", "Arccsc"]
}
-/

theorem RightDerivExprRule.arccsc
    (h_dom : x₀ < -1 ∨ x₀ > 1)
  : D₊ Arccsc x₀ = the (-1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry -- DerivExprRule.arccsc h_dom

/-
theorem_info RightDerivExprRule.arccsc {
  name := "Arc-cosecant function's right derivative (expression)",
  tags := ["_ExprRule_", "RightDerivExpr", "Arccsc"]
}
-/

end

end Calculus_21
