/-
    «Calculus_21».Limit.Infinitesimal.BigORules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.BigO


namespace BigOAt
variable {a : ℝ} {f g h r s : ℝ → ℝ}

theorem refl (f : ℝ → ℝ) : BigOAt a f f := by
  refine ⟨1, zero_lt_one, EventuallyAt.of_forall fun x => ?_⟩
  simp

theorem zero (f : ℝ → ℝ) : BigOAt a 0 f := by
  refine ⟨1, zero_lt_one, EventuallyAt.of_forall fun x => ?_⟩
  simp

theorem neg (hr : BigOAt a r f) : BigOAt a (-r) f := by
  obtain ⟨C, hC, hr⟩ := hr
  exact ⟨C, hC, hr.mono fun x hx => by simpa using hx⟩

theorem smul (hr : BigOAt a r f) (k : ℝ) : BigOAt a (k • r) f := by
  obtain ⟨C, hC, hr⟩ := hr
  refine ⟨(|k| + 1) * C, mul_pos (by positivity) hC, hr.mono fun x hx => ?_⟩
  change |k * r x| ≤ ((|k| + 1) * C) * |f x|
  rw [abs_mul]
  calc
    _ ≤ (|k| + 1) * |r x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ (|k| + 1) * (C * |f x|) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem add (hr : BigOAt a r f) (hs : BigOAt a s f) : BigOAt a (r + s) f := by
  obtain ⟨C, hC, hr⟩ := hr
  obtain ⟨D, hD, hs⟩ := hs
  refine ⟨C + D, by positivity, (hr.and hs).mono fun x hx => ?_⟩
  change |r x + s x| ≤ (C + D) * |f x|
  calc
    _ ≤ |r x| + |s x| := abs_add_le _ _
    _ ≤ (C + D) * |f x| := by nlinarith [hx.1, hx.2]

theorem sub (hr : BigOAt a r f) (hs : BigOAt a s f) : BigOAt a (r - s) f := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg

theorem trans (hr : BigOAt a r f) (hfg : BigOAt a f g) : BigOAt a r g := by
  obtain ⟨C, hC, hr⟩ := hr
  obtain ⟨D, hD, hfg⟩ := hfg
  refine ⟨C * D, mul_pos hC hD, (hr.and hfg).mono fun x hx => ?_⟩
  calc
    |r x| ≤ C * |f x| := hx.1
    _ ≤ C * (D * |g x|) := mul_le_mul_of_nonneg_left hx.2 (le_of_lt hC)
    _ = (C * D) * |g x| := (mul_assoc _ _ _).symm

theorem mul_exact (hr : BigOAt a r f) (g : ℝ → ℝ) :
    BigOAt a (r * g) (f * g) := by
  obtain ⟨C, hC, hr⟩ := hr
  refine ⟨C, hC, hr.mono fun x hx => ?_⟩
  simpa only [Pi.mul_apply, abs_mul, mul_assoc] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem exact_mul (hr : BigOAt a r f) (g : ℝ → ℝ) :
    BigOAt a (g * r) (g * f) := by
  simpa only [mul_comm] using hr.mul_exact g

theorem mul (hr : BigOAt a r f) (hs : BigOAt a s g) :
    BigOAt a (r * s) (f * g) := by
  obtain ⟨C, hC, hr⟩ := hr
  obtain ⟨D, hD, hs⟩ := hs
  refine ⟨C * D, mul_pos hC hD, (hr.and hs).mono fun x hx => ?_⟩
  change |r x * s x| ≤ (C * D) * |f x * g x|
  rw [abs_mul, abs_mul]
  calc
    _ ≤ (C * |f x|) * (D * |g x|) :=
      mul_le_mul hx.1 hx.2 (abs_nonneg _) (by positivity)
    _ = (C * D) * (|f x| * |g x|) := by ring

theorem div_exact (hr : BigOAt a r f) (g : ℝ → ℝ) :
    BigOAt a (r / g) (f / g) := by
  simpa only [div_eq_mul_inv] using hr.mul_exact g⁻¹

theorem add_abs (hr : BigOAt a r f) (hs : BigOAt a s g) :
    BigOAt a (r + s) (fun x => |f x| + |g x|) := by
  obtain ⟨C, hC, hr⟩ := hr
  obtain ⟨D, hD, hs⟩ := hs
  refine ⟨C + D, by positivity, (hr.and hs).mono fun x hx => ?_⟩
  change |r x + s x| ≤ (C + D) * |(|f x| + |g x|)|
  rw [abs_of_nonneg (by positivity : 0 ≤ |f x| + |g x|)]
  calc
    _ ≤ |r x| + |s x| := abs_add_le _ _
    _ ≤ (C + D) * (|f x| + |g x|) := by
      nlinarith [hx.1, hx.2, mul_nonneg (le_of_lt hC) (abs_nonneg (g x)),
        mul_nonneg (le_of_lt hD) (abs_nonneg (f x))]

theorem pow (hr : BigOAt a r f) (n : ℕ) : BigOAt a (r ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using (refl (a := a) (1 : ℝ → ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul hr

theorem zero_scale_iff : BigOAt a r 0 ↔ EventuallyAt a (fun x => r x = 0) := by
  constructor
  · rintro ⟨C, hC, hr⟩
    exact hr.mono fun x hx => by simpa using hx
  · intro hr
    refine ⟨1, zero_lt_one, hr.mono fun x hx => ?_⟩
    simp [hx]

theorem congr (hr : BigOAt a r f)
    (hrs : EventuallyAt a (fun x => r x = s x))
    (hfg : EventuallyAt a (fun x => f x = g x)) : BigOAt a s g := by
  obtain ⟨C, hC, hr⟩ := hr
  exact ⟨C, hC, ((hr.and hrs).and hfg).mono fun x hx => by
    simpa only [← hx.1.2, ← hx.2] using hx.1.1⟩

theorem add_of_nonneg (hr : BigOAt a r f) (hs : BigOAt a s g)
    (hfg : EventuallyAt a (fun x => 0 ≤ f x ∧ 0 ≤ g x)) :
    BigOAt a (r + s) (f + g) := by
  apply (hr.add_abs hs).trans
  refine ⟨1, zero_lt_one, hfg.mono fun x hx => ?_⟩
  simp only [Pi.add_apply, abs_of_nonneg hx.1, abs_of_nonneg hx.2,
    abs_of_nonneg (add_nonneg hx.1 hx.2), one_mul, le_refl]

end BigOAt

namespace BigOAt
variable {a L : ℝ} {f g : ℝ → ℝ}

theorem of_div_limit (hg : EventuallyNonzeroAt a g)
    (h : lim a (f / g) = the L) : BigOAt a f g := by
  apply (iff_div_eventuallyBounded hg).mpr
  have hl := FuncLimit.fromFuncLimitExpr (dom := Iii)
    ⟨1, zero_lt_one, Set.subset_univ _⟩ h
  obtain ⟨δ, hδ, hbound⟩ := hl.2 1 zero_lt_one
  refine ⟨|L| + 1, by positivity, ⟨δ, hδ, fun x hx => ?_⟩⟩
  have hh := (Nbho_abs _).mp (hbound x hx)
  change |f x / g x - L| < 1 at hh
  have ht := abs_add_le (f x / g x - L) L
  have he : f x / g x - L + L = f x / g x := by ring
  rw [he] at ht
  change |f x / g x| ≤ (|L| + 1) * |(1 : ℝ → ℝ) x|
  simp only [Pi.one_apply, abs_one, mul_one]
  linarith

theorem to_zero_limit (h : BigOAt a f g) (hg : lim a g = the 0) :
    lim a f = the 0 := by
  obtain ⟨C, hC, hbound⟩ := h
  have hl := FuncLimit.fromFuncLimitExpr (dom := Iii)
    ⟨1, zero_lt_one, Set.subset_univ _⟩ hg
  apply FuncLimit.toFuncLimitExpr (dom := Iii)
  refine ⟨⟨1, zero_lt_one, Set.subset_univ _⟩, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hδspec⟩ := hl.2 (ε / C) (by positivity)
  obtain ⟨η, hη, hs⟩ := hbound.and ⟨δ, hδ, fun x hx => (Nbho_abs _).mp (hδspec x hx)⟩
  refine ⟨η, hη, fun x hx => (Nbho_abs _).mpr ?_⟩
  have hh := hs x hx
  change |f x - 0| < ε
  rw [sub_zero]
  have ht : |g x| < ε / C := by simpa using hh.2
  calc
    |f x| ≤ C * |g x| := hh.1
    _ < C * (ε / C) := mul_lt_mul_of_pos_left ht hC
    _ = ε := by field_simp

end BigOAt
