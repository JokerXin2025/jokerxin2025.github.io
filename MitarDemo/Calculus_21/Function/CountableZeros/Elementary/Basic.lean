/-
    «Calculus_21».Function.CountableZeros.Elementary.Basic
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros.Rules

/-! # Countable zeros of basic elementary functions

All zero sets are restricted to the corresponding `RFunction` domain. In
particular, `Sqrt` has only the zero `0`, and nonpositive powers have no zeros.
-/

namespace RFunction

@[simp]
theorem zeroSet_Identity : Ident.zeroSet = {0} := by
  ext x
  simp [zeroSet, Ident]

@[simp]
theorem zeroSet_Abs : Abs.zeroSet = {0} := by
  ext x
  simp [zeroSet, Abs]

@[simp]
theorem zeroSet_Sqrt : Sqrt.zeroSet = {0} := by
  ext x
  simp only [zeroSet, Sqrt, Set.mem_setOf_eq, Set.mem_Ici, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact (Real.sqrt_eq_zero hx.1).mp hx.2
  · rintro rfl
    simp

/-- A positive real exponent includes the origin; every other exponent uses
the strictly positive domain and has no zeros. -/
theorem zeroSet_Power (a : ℝ) :
    (Power a).zeroSet = if 0 < a then {0} else ∅ := by
  by_cases ha : 0 < a
  · ext x
    simp only [zeroSet, Power, ha, ↓reduceIte, Set.mem_setOf_eq, Set.mem_Ici,
      Set.mem_singleton_iff]
    constructor
    · intro hx
      exact (Real.rpow_eq_zero hx.1 ha.ne').mp hx.2
    · rintro rfl
      simp [pow, ha.ne']
  · ext x
    simp only [zeroSet, Power, ha, ↓reduceIte, Set.mem_setOf_eq, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (Real.rpow_pos_of_pos hx.1 a).ne' hx.2

/-- Positive integer powers have the single zero `0`; nonpositive powers
exclude the origin from their domain and have no zeros. -/
theorem zeroSet_NPower (n : ℤ) :
    (NPower n).zeroSet = if 0 < n then {0} else ∅ := by
  by_cases hn : 0 < n
  · ext x
    simp [zeroSet, NPower, hn, npow, zpow_eq_zero_iff hn.ne']
  · ext x
    simp only [zeroSet, NPower, hn, ↓reduceIte, Set.mem_setOf_eq,
      Set.mem_empty_iff_false, iff_false]
    exact fun hx => zpow_ne_zero n hx.1 hx.2

@[simp]
theorem zeroSet_Exp : Exp.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Exp, Real.exp_ne_zero]

theorem zeroSet_Expow {a : ℝ} (ha : 0 < a) : (Expow a).zeroSet = ∅ := by
  ext x
  simp [zeroSet, Expow, (Real.rpow_pos_of_pos ha x).ne']

@[simp]
theorem zeroSet_Ln : Ln.zeroSet = {1} := by
  ext x
  simp only [zeroSet, Ln, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Real.eq_one_of_pos_of_log_eq_zero hx.1 hx.2
  · rintro rfl
    simp [ln]

/-- Only a nonzero logarithm of the base is needed for the zero-set calculation. -/
theorem zeroSet_Log {a : ℝ} (ha : ln a ≠ 0) : (Log a).zeroSet = {1} := by
  have ha' : Real.log a ≠ 0 := ha
  ext x
  simp only [zeroSet, Log, Set.mem_setOf_eq, Set.mem_Ioi, log,
    div_eq_zero_iff, ha', or_false, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Real.eq_one_of_pos_of_log_eq_zero hx.1 hx.2
  · rintro rfl
    simp

namespace CountableZeros

theorem Constant {c : ℝ} (hc : c ≠ 0) : (_root_.Const c).CountableZeros :=
  of_ne fun _ _ => hc

theorem Identity : _root_.Ident.CountableZeros := by
  change _root_.Ident.zeroSet.Countable
  rw [zeroSet_Identity]
  exact Set.countable_singleton 0

theorem Abs : _root_.Abs.CountableZeros := by
  change _root_.Abs.zeroSet.Countable
  rw [zeroSet_Abs]
  exact Set.countable_singleton 0

theorem Sqrt : _root_.Sqrt.CountableZeros := by
  change _root_.Sqrt.zeroSet.Countable
  rw [zeroSet_Sqrt]
  exact Set.countable_singleton 0

theorem Power (a : ℝ) : (_root_.Power a).CountableZeros := by
  change (_root_.Power a).zeroSet.Countable
  rw [zeroSet_Power]
  split
  · exact Set.countable_singleton 0
  · exact Set.countable_empty

theorem NPower (n : ℤ) : (_root_.NPower n).CountableZeros := by
  change (_root_.NPower n).zeroSet.Countable
  rw [zeroSet_NPower]
  split
  · exact Set.countable_singleton 0
  · exact Set.countable_empty

theorem Exp : _root_.Exp.CountableZeros :=
  of_ne fun x _ => Real.exp_ne_zero x

theorem Expow {a : ℝ} (ha : 0 < a) : (_root_.Expow a).CountableZeros :=
  of_ne fun x _ => (Real.rpow_pos_of_pos ha x).ne'

theorem Ln : _root_.Ln.CountableZeros :=
  of_injOn Real.log_injOn_pos

theorem log_of_log_ne_zero {a : ℝ} (ha : ln a ≠ 0) :
    (_root_.Log a).CountableZeros := by
  change (_root_.Log a).zeroSet.Countable
  rw [zeroSet_Log ha]
  exact Set.countable_singleton 1

theorem Log {a : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) :
    (_root_.Log a).CountableZeros := by
  apply log_of_log_ne_zero
  exact Real.log_ne_zero_of_pos_of_ne_one ha ha₁

end CountableZeros

end RFunction
