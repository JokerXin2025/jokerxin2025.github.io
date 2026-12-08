/-
    «Calculus_21».Function.CountableZeros.Total
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros

/-! # Countable zeros of total real maps

These adapters keep the predicate on `RFunction`. Operations on total real maps
need their own rules: a totalized inverse still vanishes at zeros of its input,
and a totalized quotient also vanishes at zeros of its denominator.
-/

namespace RFunction.CountableZeros

theorem total_of_ne {f : ℝ → ℝ} (h : ∀ x, f x ≠ 0) :
    (total f).CountableZeros :=
  of_ne fun x _ => h x

theorem total_of_injective {f : ℝ → ℝ} (h : Function.Injective f) :
    (total f).CountableZeros :=
  of_injective h

/-- A pointwise implication of zero equations suffices for total maps. -/
theorem total_mono {f g : ℝ → ℝ} (h : (total f).CountableZeros)
    (hzero : ∀ x, g x = 0 → f x = 0) : (total g).CountableZeros := by
  rw [countableZeros_total] at h ⊢
  exact h.mono fun x hx => hzero x hx

theorem total_constant {c : ℝ} (hc : c ≠ 0) :
    (total (fun _ : ℝ ↦ c)).CountableZeros :=
  total_of_ne fun _ => hc

theorem total_id : (total (id : ℝ → ℝ)).CountableZeros :=
  total_of_injective Function.injective_id

theorem total_add_const (k : ℝ) : (total (k + ·)).CountableZeros :=
  total_of_injective fun _ _ h => add_left_cancel h

theorem total_sub_const (k : ℝ) : (total (k - ·)).CountableZeros :=
  total_of_injective fun _ _ h => sub_right_injective h

theorem total_neg {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ -f x)).CountableZeros :=
  total_mono h fun _ hx => neg_eq_zero.mp hx

theorem total_inv {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ (f x)⁻¹)).CountableZeros :=
  total_mono h fun _ hx => inv_eq_zero.mp hx

theorem total_mul {f g : ℝ → ℝ} (hf : (total f).CountableZeros)
    (hg : (total g).CountableZeros) :
    (total (fun x ↦ f x * g x)).CountableZeros := by
  rw [countableZeros_total] at hf hg ⊢
  simpa only [mul_eq_zero, Set.setOf_or] using hf.union hg

theorem total_div {f g : ℝ → ℝ} (hf : (total f).CountableZeros)
    (hg : (total g).CountableZeros) :
    (total (fun x ↦ f x / g x)).CountableZeros := by
  rw [countableZeros_total] at hf hg ⊢
  simpa only [div_eq_zero_iff, Set.setOf_or] using hf.union hg

theorem total_smul {f : ℝ → ℝ} {k : ℝ} (h : (total f).CountableZeros)
    (hk : k ≠ 0) : (total (k • f)).CountableZeros :=
  total_mono h fun _ hx => (mul_eq_zero.mp hx).resolve_left hk

theorem total_abs {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ |f x|)).CountableZeros :=
  total_mono h fun _ hx => abs_eq_zero.mp hx

theorem total_natPow_zero (f : ℝ → ℝ) :
    (total (fun x ↦ f x ^ (0 : ℕ))).CountableZeros :=
  total_of_ne fun _ => by simp

theorem total_natPow {f : ℝ → ℝ} (h : (total f).CountableZeros) (n : ℕ) :
    (total (fun x ↦ f x ^ n)).CountableZeros :=
  total_mono h fun _ hx => by
    by_contra hn
    exact pow_ne_zero n hn hx

theorem total_intPow_zero (f : ℝ → ℝ) :
    (total (fun x ↦ f x ^ (0 : ℤ))).CountableZeros :=
  total_of_ne fun _ => by simp

theorem total_intPow {f : ℝ → ℝ} (h : (total f).CountableZeros) (n : ℤ) :
    (total (fun x ↦ f x ^ n)).CountableZeros :=
  total_mono h fun _ hx => by
    by_contra hn
    exact zpow_ne_zero n hn hx

theorem total_comp_of_injective {f g : ℝ → ℝ} (hf : (total f).CountableZeros)
    (hg : Function.Injective g) : (total (f ∘ g)).CountableZeros := by
  rw [countableZeros_total] at hf ⊢
  exact hf.preimage hg

theorem total_exp (f : ℝ → ℝ) : (total (fun x ↦ exp (f x))).CountableZeros :=
  total_of_ne fun _ => Real.exp_ne_zero _

theorem total_cosh (f : ℝ → ℝ) : (total (fun x ↦ cosh (f x))).CountableZeros :=
  total_of_ne fun _ => (Real.cosh_pos _).ne'

theorem total_sinh {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ sinh (f x))).CountableZeros :=
  total_mono h fun _ hx => by
    by_contra hn
    exact Sinh_ne_zero_iff.mpr hn hx

theorem total_tanh {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ tanh (f x))).CountableZeros :=
  total_mono h fun _ hx => by
    by_contra hn
    exact Tanh_ne_zero_iff.mpr hn hx

theorem total_sech (f : ℝ → ℝ) : (total (fun x ↦ sech (f x))).CountableZeros := by
  simpa only [sech, one_div] using total_inv (total_cosh f)

theorem total_csch {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ csch (f x))).CountableZeros := by
  simpa only [csch, one_div] using total_inv (total_sinh h)

theorem total_coth {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ coth (f x))).CountableZeros := by
  simpa only [coth, one_div] using total_inv (total_tanh h)

theorem total_sin_basic : (total sin).CountableZeros := Sin

theorem total_cos_basic : (total cos).CountableZeros := Cos

theorem total_tan_basic : (total tan).CountableZeros := by
  change (total (fun x ↦ tan x)).CountableZeros
  simpa only [Real.tan_eq_sin_div_cos] using total_div total_sin_basic total_cos_basic

theorem total_cot_basic : (total cot).CountableZeros := by
  change (total (fun x ↦ cot x)).CountableZeros
  simpa only [Real.cot_eq_cos_div_sin] using total_div total_cos_basic total_sin_basic

theorem total_sec_basic : (total sec).CountableZeros := by
  change (total (fun x ↦ sec x)).CountableZeros
  simpa only [sec, one_div] using total_inv total_cos_basic

theorem total_csc_basic : (total csc).CountableZeros := by
  change (total (fun x ↦ csc x)).CountableZeros
  simpa only [csc, one_div] using total_inv total_sin_basic

theorem total_sin {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ sin (f x))).CountableZeros :=
  total_comp_of_injective total_sin_basic hf

theorem total_cos {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ cos (f x))).CountableZeros :=
  total_comp_of_injective total_cos_basic hf

theorem total_tan {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ tan (f x))).CountableZeros :=
  total_comp_of_injective total_tan_basic hf

theorem total_cot {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ cot (f x))).CountableZeros :=
  total_comp_of_injective total_cot_basic hf

theorem total_sec {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ sec (f x))).CountableZeros :=
  total_comp_of_injective (f := sec) (g := f) total_sec_basic hf

theorem total_csc {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ csc (f x))).CountableZeros :=
  total_comp_of_injective (f := csc) (g := f) total_csc_basic hf

theorem total_ln_basic : (total ln).CountableZeros := by
  rw [countableZeros_total]
  simpa only [ln, Real.log_eq_zero, Set.setOf_or, Set.setOf_eq_eq_singleton] using
    (Set.countable_singleton (0 : ℝ)).union
      ((Set.countable_singleton (1 : ℝ)).union (Set.countable_singleton (-1 : ℝ)))

theorem total_ln {f : ℝ → ℝ} (hf : Function.Injective f) :
    (total (fun x ↦ ln (f x))).CountableZeros :=
  total_comp_of_injective total_ln_basic hf

theorem total_log_basic {a : ℝ} (ha : ln a ≠ 0) : (total (log a)).CountableZeros := by
  change (total (fun x ↦ log a x)).CountableZeros
  simpa only [log, ln] using total_div total_ln_basic (total_constant ha)

theorem total_log {a : ℝ} {f : ℝ → ℝ} (ha : ln a ≠ 0)
    (hf : Function.Injective f) : (total (fun x ↦ log a (f x))).CountableZeros :=
  total_comp_of_injective (total_log_basic ha) hf

theorem total_sqrt {f : ℝ → ℝ} (h : ∀ x, 0 < f x) :
    (total (fun x ↦ sqrt (f x))).CountableZeros :=
  total_of_ne fun x => (Real.sqrt_pos.mpr (h x)).ne'

theorem total_rpow {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, 0 < f x) :
    (total (fun x ↦ f x ^ a)).CountableZeros :=
  total_of_ne fun x => (Real.rpow_pos_of_pos (h x) a).ne'

theorem total_expow {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) :
    (total (fun x ↦ a ^ f x)).CountableZeros :=
  total_of_ne fun x => (Real.rpow_pos_of_pos ha (f x)).ne'

theorem total_arcsin {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ arcsin (f x))).CountableZeros :=
  total_mono h fun _ hx => Real.arcsin_eq_zero_iff.mp hx

theorem total_arctan {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ arctan (f x))).CountableZeros :=
  total_mono h fun _ hx => Real.arctan_eq_zero_iff.mp hx

theorem total_arccot (f : ℝ → ℝ) :
    (total (fun x ↦ arccot (f x))).CountableZeros :=
  total_of_ne fun x => (sub_pos.mpr (Real.arctan_lt_pi_div_two (f x))).ne'

theorem total_arccsc {f : ℝ → ℝ} (h : (total f).CountableZeros) :
    (total (fun x ↦ arccsc (f x))).CountableZeros := by
  simpa only [arccsc] using total_arcsin (total_inv h)

theorem total_arccos {f : ℝ → ℝ} (h : ∀ x, f x < 1) :
    (total (fun x ↦ arccos (f x))).CountableZeros :=
  total_of_ne fun x => (Real.arccos_pos.mpr (h x)).ne'

theorem total_arcsec {f : ℝ → ℝ} (h : ∀ x, (f x)⁻¹ < 1) :
    (total (fun x ↦ arcsec (f x))).CountableZeros :=
  total_arccos h

/-! Explicit base cases keep rule matching independent of eta expansion. -/

theorem total_abs_basic : (total abs).CountableZeros := total_abs total_id
theorem total_natPow_basic (n : ℕ) :
    (total (fun x : ℝ ↦ x ^ n)).CountableZeros := total_natPow total_id n
theorem total_intPow_basic (n : ℤ) :
    (total (fun x : ℝ ↦ x ^ n)).CountableZeros := total_intPow total_id n
theorem total_npow (n : ℤ) : (total (npow n)).CountableZeros := total_intPow_basic n
theorem total_comp_npow {f : ℝ → ℝ} (h : (total f).CountableZeros) (n : ℤ) :
    (total (npow n ∘ f)).CountableZeros := total_intPow h n
theorem total_exp_basic : (total exp).CountableZeros := total_exp id
theorem total_cosh_basic : (total cosh).CountableZeros := total_cosh id
theorem total_sinh_basic : (total sinh).CountableZeros := total_sinh total_id
theorem total_tanh_basic : (total tanh).CountableZeros := total_tanh total_id
theorem total_sech_basic : (total sech).CountableZeros := total_sech id
theorem total_csch_basic : (total csch).CountableZeros := total_csch total_id
theorem total_coth_basic : (total coth).CountableZeros := total_coth total_id
theorem total_arcsin_basic : (total arcsin).CountableZeros := total_arcsin total_id
theorem total_arctan_basic : (total arctan).CountableZeros := total_arctan total_id
theorem total_arccot_basic : (total arccot).CountableZeros := total_arccot id
theorem total_arccsc_basic : (total arccsc).CountableZeros := total_arccsc total_id

end RFunction.CountableZeros
