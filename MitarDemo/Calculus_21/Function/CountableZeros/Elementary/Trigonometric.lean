/-
    «Calculus_21».Function.CountableZeros.Elementary.Trigonometric
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros.Rules

/-! # Domain-relative zeros of trigonometric functions -/

namespace RFunction

private theorem sinh_eq_zero_iff {x : ℝ} : sinh x = 0 ↔ x = 0 := by
  simpa only [not_not] using not_congr (Sinh_ne_zero_iff (x := x))

@[simp]
theorem zeroSet_Sec : Sec.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Sec, sec]

@[simp]
theorem zeroSet_Csc : Csc.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Csc, csc]

@[simp]
theorem zeroSet_Sinh : Sinh.zeroSet = {0} := by
  ext x
  simp [zeroSet, Sinh, sinh_eq_zero_iff]

@[simp]
theorem zeroSet_Cosh : Cosh.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Cosh, (Real.cosh_pos x).ne']

@[simp]
theorem zeroSet_Tanh : Tanh.zeroSet = {0} := by
  ext x
  simp [zeroSet, Tanh, Real.tanh_eq_sinh_div_cosh, sinh_eq_zero_iff,
    (Real.cosh_pos x).ne']

@[simp]
theorem zeroSet_Coth : Coth.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Coth, coth, Real.tanh_eq_sinh_div_cosh, sinh_eq_zero_iff,
    (Real.cosh_pos x).ne']

@[simp]
theorem zeroSet_Sech : Sech.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Sech, sech, (Real.cosh_pos x).ne']

@[simp]
theorem zeroSet_Csch : Csch.zeroSet = ∅ := by
  ext x
  simp [zeroSet, Csch, csch, sinh_eq_zero_iff]

@[simp]
theorem zeroSet_Arcsin : Arcsin.zeroSet = {0} := by
  ext x
  simp only [zeroSet, Arcsin, Set.mem_setOf_eq, Set.mem_Icc,
    Real.arcsin_eq_zero_iff, Set.mem_singleton_iff]
  constructor
  · exact fun hx => hx.2
  · rintro rfl
    norm_num

/-- Unlike the totalized real arccosine, `Arccos` has only one zero in its domain. -/
@[simp]
theorem zeroSet_Arccos : Arccos.zeroSet = {1} := by
  ext x
  simp only [zeroSet, Arccos, Set.mem_setOf_eq, Set.mem_Icc,
    Real.arccos_eq_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx⟩, hzero⟩
    exact le_antisymm hx hzero
  · rintro rfl
    norm_num

@[simp]
theorem zeroSet_Arctan : Arctan.zeroSet = {0} := by
  ext x
  simp [zeroSet, Arctan, Real.arctan_eq_zero_iff]

@[simp]
theorem zeroSet_Arccot : Arccot.zeroSet = ∅ := by
  ext x
  have hpos : 0 < arccot x := sub_pos.mpr (Real.arctan_lt_pi_div_two x)
  simp [zeroSet, Arccot, hpos.ne']

/-- The restriction to `(-∞, -1] ∪ [1, ∞)` removes the interval of extra
zeros created by the totalized real arcsecant. -/
@[simp]
theorem zeroSet_Arcsec : Arcsec.zeroSet = {1} := by
  ext x
  simp only [zeroSet, Arcsec, arcsec, Set.mem_setOf_eq, Set.mem_union,
    Set.mem_Iic, Set.mem_Ici, Real.arccos_eq_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hdom, hzero⟩
    obtain ⟨hpos, hle⟩ := one_le_inv_iff₀.mp hzero
    rcases hdom with hneg | hge
    · linarith
    · exact le_antisymm hle hge
  · rintro rfl
    norm_num

@[simp]
theorem zeroSet_Arccsc : Arccsc.zeroSet = ∅ := by
  ext x
  simp only [zeroSet, Arccsc, arccsc, Set.mem_setOf_eq, Set.mem_union,
    Set.mem_Iic, Set.mem_Ici, Real.arcsin_eq_zero_iff, inv_eq_zero,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨hdom, rfl⟩
  norm_num at hdom

namespace CountableZeros

theorem Sin : RFunction.CountableZeros _root_.Sin := by
  exact (Set.countable_range (fun n : ℤ ↦ (n : ℝ) * Real.pi)).mono
    (fun _ hx => Real.sin_eq_zero_iff.mp hx.2)

theorem Cos : RFunction.CountableZeros _root_.Cos := by
  apply (Set.countable_range (fun n : ℤ ↦ (2 * (n : ℝ) + 1) * Real.pi / 2)).mono
  intro x hx
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hx.2
  exact ⟨n, hn.symm⟩

theorem Tan : RFunction.CountableZeros _root_.Tan := by
  apply Set.Countable.mono (s₂ := _root_.Sin.zeroSet) _ Sin
  intro x hx
  refine ⟨Set.mem_univ _, ?_⟩
  have hzero : sin x / cos x = 0 := by
    simpa only [_root_.Tan, Real.tan_eq_sin_div_cos] using hx.2
  exact (div_eq_zero_iff.mp hzero).resolve_right hx.1

theorem Cot : RFunction.CountableZeros _root_.Cot := by
  apply Set.Countable.mono (s₂ := _root_.Cos.zeroSet) _ Cos
  intro x hx
  refine ⟨Set.mem_univ _, ?_⟩
  have hzero : cos x / sin x = 0 := by
    simpa only [_root_.Cot, Real.cot_eq_cos_div_sin] using hx.2
  exact (div_eq_zero_iff.mp hzero).resolve_right hx.1

theorem Sec : RFunction.CountableZeros _root_.Sec := by
  simp [RFunction.CountableZeros]

theorem Csc : RFunction.CountableZeros _root_.Csc := by
  simp [RFunction.CountableZeros]

theorem Sinh : RFunction.CountableZeros _root_.Sinh := by
  simp [RFunction.CountableZeros]

theorem Cosh : RFunction.CountableZeros _root_.Cosh := by
  simp [RFunction.CountableZeros]

theorem Tanh : RFunction.CountableZeros _root_.Tanh := by
  simp [RFunction.CountableZeros]

theorem Coth : RFunction.CountableZeros _root_.Coth := by
  simp [RFunction.CountableZeros]

theorem Sech : RFunction.CountableZeros _root_.Sech := by
  simp [RFunction.CountableZeros]

theorem Csch : RFunction.CountableZeros _root_.Csch := by
  simp [RFunction.CountableZeros]

theorem Arcsin : RFunction.CountableZeros _root_.Arcsin := by
  simp [RFunction.CountableZeros]

theorem Arccos : RFunction.CountableZeros _root_.Arccos := by
  simp [RFunction.CountableZeros]

theorem Arctan : RFunction.CountableZeros _root_.Arctan := by
  simp [RFunction.CountableZeros]

theorem Arccot : RFunction.CountableZeros _root_.Arccot := by
  simp [RFunction.CountableZeros]

theorem Arcsec : RFunction.CountableZeros _root_.Arcsec := by
  simp [RFunction.CountableZeros]

theorem Arccsc : RFunction.CountableZeros _root_.Arccsc := by
  simp [RFunction.CountableZeros]

end CountableZeros

end RFunction
