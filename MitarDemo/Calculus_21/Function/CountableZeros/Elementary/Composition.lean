/-
    «Calculus_21».Function.CountableZeros.Elementary.Composition
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros.Elementary
import Calculus_21.Function.CountableZeros.Composition

/-! # Zeros of compositions with elementary functions

The zero set of the outer function determines which fibers of the inner
function matter. In particular, logarithms require control of the fiber at
`1`, whereas square roots and absolute values preserve the zero set.
-/

namespace RFunction

@[simp]
theorem zeroSet_Identity_comp (G : RFunction) : (Ident ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Identity G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Abs_comp (G : RFunction) : (Abs ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Abs G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Sqrt_comp (G : RFunction) : (Sqrt ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Sqrt G).trans (fiber_zero G)

theorem zeroSet_Power_comp (a : ℝ) (G : RFunction) :
    (Power a ⊙ G).zeroSet = if 0 < a then G.zeroSet else ∅ := by
  by_cases ha : 0 < a
  · rw [if_pos ha]
    exact (zeroSet_comp_of_singleton (by simpa [ha] using zeroSet_Power a) G).trans
      (fiber_zero G)
  · rw [if_neg ha]
    exact zeroSet_comp_of_empty (by simpa [ha] using zeroSet_Power a) G

theorem zeroSet_NPower_comp (n : ℤ) (G : RFunction) :
    (NPower n ⊙ G).zeroSet = if 0 < n then G.zeroSet else ∅ := by
  by_cases hn : 0 < n
  · rw [if_pos hn]
    exact (zeroSet_comp_of_singleton (by simpa [hn] using zeroSet_NPower n) G).trans
      (fiber_zero G)
  · rw [if_neg hn]
    exact zeroSet_comp_of_empty (by simpa [hn] using zeroSet_NPower n) G

@[simp]
theorem zeroSet_Exp_comp (G : RFunction) : (Exp ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Exp G

theorem zeroSet_Expow_comp {a : ℝ} (ha : 0 < a) (G : RFunction) :
    (Expow a ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty (zeroSet_Expow ha) G

@[simp]
theorem zeroSet_Ln_comp (G : RFunction) :
    (Ln ⊙ G).zeroSet = (G - Const 1).zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Ln G).trans (fiber_eq_zeroSet_sub_constant G 1)

theorem zeroSet_Log_comp {a : ℝ} (ha : ln a ≠ 0) (G : RFunction) :
    (Log a ⊙ G).zeroSet = (G - Const 1).zeroSet :=
  (zeroSet_comp_of_singleton (zeroSet_Log ha) G).trans
    (fiber_eq_zeroSet_sub_constant G 1)

@[simp]
theorem zeroSet_Sec_comp (G : RFunction) : (Sec ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Sec G

@[simp]
theorem zeroSet_Csc_comp (G : RFunction) : (Csc ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Csc G

@[simp]
theorem zeroSet_Sinh_comp (G : RFunction) : (Sinh ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Sinh G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Cosh_comp (G : RFunction) : (Cosh ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Cosh G

@[simp]
theorem zeroSet_Tanh_comp (G : RFunction) : (Tanh ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Tanh G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Coth_comp (G : RFunction) : (Coth ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Coth G

@[simp]
theorem zeroSet_Sech_comp (G : RFunction) : (Sech ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Sech G

@[simp]
theorem zeroSet_Csch_comp (G : RFunction) : (Csch ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Csch G

@[simp]
theorem zeroSet_Arcsin_comp (G : RFunction) : (Arcsin ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Arcsin G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Arccos_comp (G : RFunction) :
    (Arccos ⊙ G).zeroSet = (G - Const 1).zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Arccos G).trans
    (fiber_eq_zeroSet_sub_constant G 1)

@[simp]
theorem zeroSet_Arctan_comp (G : RFunction) : (Arctan ⊙ G).zeroSet = G.zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Arctan G).trans (fiber_zero G)

@[simp]
theorem zeroSet_Arccot_comp (G : RFunction) : (Arccot ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Arccot G

@[simp]
theorem zeroSet_Arcsec_comp (G : RFunction) :
    (Arcsec ⊙ G).zeroSet = (G - Const 1).zeroSet :=
  (zeroSet_comp_of_singleton zeroSet_Arcsec G).trans
    (fiber_eq_zeroSet_sub_constant G 1)

@[simp]
theorem zeroSet_Arccsc_comp (G : RFunction) : (Arccsc ⊙ G).zeroSet = ∅ :=
  zeroSet_comp_of_empty zeroSet_Arccsc G

theorem zeroSet_Constant_comp {c : ℝ} (hc : c ≠ 0) (G : RFunction) :
    (Const c ⊙ G).zeroSet = ∅ := by
  apply zeroSet_comp_of_empty _ G
  ext x
  simp [zeroSet, Const, const, hc]

namespace CountableZeros

theorem identity_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Ident ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Identity_comp] using hG

theorem abs_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Abs ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Abs_comp] using hG

theorem sqrt_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Sqrt ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Sqrt_comp] using hG

theorem power_comp {G : RFunction} (hG : G.CountableZeros) (a : ℝ) :
    (_root_.Power a ⊙ G).CountableZeros := by
  change (_root_.Power a ⊙ G).zeroSet.Countable
  rw [zeroSet_Power_comp]
  split
  · exact hG
  · exact Set.countable_empty

theorem power_comp_of_nonpos {a : ℝ} (ha : a ≤ 0) (G : RFunction) :
    (_root_.Power a ⊙ G).CountableZeros := by
  simp only [CountableZeros, zeroSet_Power_comp, if_neg (not_lt_of_ge ha),
    Set.countable_empty]

theorem npower_comp {G : RFunction} (hG : G.CountableZeros) (n : ℤ) :
    (_root_.NPower n ⊙ G).CountableZeros := by
  change (_root_.NPower n ⊙ G).zeroSet.Countable
  rw [zeroSet_NPower_comp]
  split
  · exact hG
  · exact Set.countable_empty

theorem npower_comp_of_nonpos {n : ℤ} (hn : n ≤ 0) (G : RFunction) :
    (_root_.NPower n ⊙ G).CountableZeros := by
  simp only [CountableZeros, zeroSet_NPower_comp, if_neg (not_lt_of_ge hn),
    Set.countable_empty]

theorem exp_comp (G : RFunction) : (_root_.Exp ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Exp G

theorem expow_comp {a : ℝ} (ha : 0 < a) (G : RFunction) :
    (_root_.Expow a ⊙ G).CountableZeros :=
  comp_of_empty (zeroSet_Expow ha) G

theorem ln_comp {G : RFunction} (hG : (G - _root_.Const 1).CountableZeros) :
    (_root_.Ln ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Ln_comp] using hG

theorem log_comp_of_log_ne_zero {G : RFunction} {a : ℝ}
    (hG : (G - _root_.Const 1).CountableZeros) (ha : ln a ≠ 0) :
    (_root_.Log a ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Log_comp ha] using hG

theorem log_comp {G : RFunction} {a : ℝ}
    (hG : (G - _root_.Const 1).CountableZeros) (ha : 0 < a) (ha₁ : a ≠ 1) :
    (_root_.Log a ⊙ G).CountableZeros :=
  hG.log_comp_of_log_ne_zero (Real.log_ne_zero_of_pos_of_ne_one ha ha₁)

theorem sec_comp (G : RFunction) : (_root_.Sec ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Sec G

theorem csc_comp (G : RFunction) : (_root_.Csc ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Csc G

theorem sinh_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Sinh ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Sinh_comp] using hG

theorem cosh_comp (G : RFunction) : (_root_.Cosh ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Cosh G

theorem tanh_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Tanh ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Tanh_comp] using hG

theorem coth_comp (G : RFunction) : (_root_.Coth ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Coth G

theorem sech_comp (G : RFunction) : (_root_.Sech ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Sech G

theorem csch_comp (G : RFunction) : (_root_.Csch ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Csch G

theorem arcsin_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Arcsin ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Arcsin_comp] using hG

theorem arccos_comp {G : RFunction} (hG : (G - _root_.Const 1).CountableZeros) :
    (_root_.Arccos ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Arccos_comp] using hG

theorem arctan_comp {G : RFunction} (hG : G.CountableZeros) :
    (_root_.Arctan ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Arctan_comp] using hG

theorem arccot_comp (G : RFunction) : (_root_.Arccot ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Arccot G

theorem arcsec_comp {G : RFunction} (hG : (G - _root_.Const 1).CountableZeros) :
    (_root_.Arcsec ⊙ G).CountableZeros := by
  simpa only [CountableZeros, zeroSet_Arcsec_comp] using hG

theorem arccsc_comp (G : RFunction) : (_root_.Arccsc ⊙ G).CountableZeros :=
  comp_of_empty zeroSet_Arccsc G

theorem constant_comp {c : ℝ} (hc : c ≠ 0) (G : RFunction) :
    (_root_.Const c ⊙ G).CountableZeros := by
  simp only [CountableZeros, zeroSet_Constant_comp hc, Set.countable_empty]

end CountableZeros

end RFunction
