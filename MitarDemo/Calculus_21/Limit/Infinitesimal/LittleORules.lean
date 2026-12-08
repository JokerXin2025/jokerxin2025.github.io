/-
    «Calculus_21».Limit.Infinitesimal.LittleORules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.BigORules

namespace LittleOAt
variable {a : ℝ} {f g r s h : ℝ → ℝ}

theorem neg (hr : LittleOAt a r f) : LittleOAt a (-r) f := by
  intro ε hε
  simpa only [Pi.neg_apply, abs_neg] using hr ε hε

theorem add (hr : LittleOAt a r f) (hs : LittleOAt a s f) :
    LittleOAt a (r + s) f := by
  intro ε hε
  exact ((hr (ε / 2) (by positivity)).and (hs (ε / 2) (by positivity))).mono
    fun x hx => by
      change |r x + s x| ≤ ε * |f x|
      calc
        _ ≤ |r x| + |s x| := abs_add_le _ _
        _ ≤ ε * |f x| := by linarith [hx.1, hx.2]

theorem sub (hr : LittleOAt a r f) (hs : LittleOAt a s f) :
    LittleOAt a (r - s) f := by
  simpa only [sub_eq_add_neg] using hr.add hs.neg

theorem trans_bigO (hr : LittleOAt a r f) (hfg : BigOAt a f g) :
    LittleOAt a r g := by
  obtain ⟨C, hC, hfg⟩ := hfg
  intro ε hε
  exact ((hr (ε / C) (by positivity)).and hfg).mono fun x hx => by
    calc
      |r x| ≤ (ε / C) * |f x| := hx.1
      _ ≤ (ε / C) * (C * |g x|) := mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = ε * |g x| := by field_simp

theorem isBigO (hr : LittleOAt a r f) : BigOAt a r f := ⟨1, zero_lt_one, hr 1 zero_lt_one⟩

theorem trans (hr : LittleOAt a r f) (hf : LittleOAt a f g) :
    LittleOAt a r g := hr.trans_bigO hf.isBigO

theorem bigO_mul (hr : LittleOAt a r f) (hs : BigOAt a s g) :
    LittleOAt a (r * s) (f * g) := by
  obtain ⟨C, hC, hs⟩ := hs
  intro ε hε
  exact ((hr (ε / C) (by positivity)).and hs).mono fun x hx => by
    change |r x * s x| ≤ ε * |f x * g x|
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ((ε / C) * |f x|) * (C * |g x|) :=
        mul_le_mul hx.1 hx.2 (abs_nonneg _) (by positivity)
      _ = ε * (|f x| * |g x|) := by field_simp

theorem mul_bigO (hr : BigOAt a r f) (hs : LittleOAt a s g) :
    LittleOAt a (r * s) (f * g) := by
  simpa only [mul_comm] using hs.bigO_mul hr

theorem mul_exact (hr : LittleOAt a r f) (g : ℝ → ℝ) :
    LittleOAt a (r * g) (f * g) := by
  intro ε hε
  exact (hr ε hε).mono fun x hx => by
    simpa only [Pi.mul_apply, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))

theorem exact_mul (hr : LittleOAt a r f) (g : ℝ → ℝ) :
    LittleOAt a (g * r) (g * f) := by
  simpa only [mul_comm] using hr.mul_exact g

theorem mul (hr : LittleOAt a r f) (hs : LittleOAt a s g) :
    LittleOAt a (r * s) (f * g) := by
  intro ε hε
  exact ((hr ε hε).and (hs 1 zero_lt_one)).mono fun x hx => by
    change |r x * s x| ≤ ε * |f x * g x|
    rw [abs_mul, abs_mul]
    have hh : |s x| ≤ |g x| := by simpa using hx.2
    calc
      _ ≤ (ε * |f x|) * |g x| := mul_le_mul hx.1 hh (abs_nonneg _) (by positivity)
      _ = _ := mul_assoc _ _ _

/-- This estimate uses Lean's totalized division, including at zeros of `g`. -/
theorem div_exact (hr : LittleOAt a r f) (g : ℝ → ℝ) :
    LittleOAt a (r / g) (f / g) := by
  simpa only [div_eq_mul_inv] using hr.mul_exact g⁻¹

theorem smul (hr : LittleOAt a r f) (C : ℝ) : LittleOAt a (C • r) f := by
  intro ε hε
  have hC : 0 < |C| + 1 := by positivity
  exact (hr (ε / (|C| + 1)) (by positivity)).mono fun x hx => by
    change |C * r x| ≤ ε * |f x|
    rw [abs_mul]
    calc
      _ ≤ (|C| + 1) * |r x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ (|C| + 1) * (ε / (|C| + 1) * |f x|) :=
        mul_le_mul_of_nonneg_left hx (le_of_lt hC)
      _ = _ := by field_simp

theorem add_abs (hr : LittleOAt a r f) (hs : LittleOAt a s g) :
    LittleOAt a (r + s) (fun x => |f x| + |g x|) := by
  intro ε hε
  exact ((hr ε hε).and (hs ε hε)).mono fun x hx => by
    change |r x + s x| ≤ ε * |(|f x| + |g x|)|
    rw [abs_of_nonneg (by positivity : 0 ≤ |f x| + |g x|)]
    calc
      _ ≤ |r x| + |s x| := abs_add_le _ _
      _ ≤ ε * (|f x| + |g x|) := by nlinarith [hx.1, hx.2]

theorem add_of_nonneg (hr : LittleOAt a r f) (hs : LittleOAt a s g)
    (hfg : EventuallyAt a (fun x => 0 ≤ f x ∧ 0 ≤ g x)) :
    LittleOAt a (r + s) (f + g) := by
  apply (hr.add_abs hs).trans_bigO
  refine ⟨1, zero_lt_one, hfg.mono fun x hx => ?_⟩
  simp only [Pi.add_apply, abs_of_nonneg hx.1, abs_of_nonneg hx.2,
    abs_of_nonneg (add_nonneg hx.1 hx.2), one_mul, le_refl]

theorem congr (hr : LittleOAt a r f)
    (hrs : EventuallyAt a (fun x => r x = s x))
    (hfg : EventuallyAt a (fun x => f x = g x)) : LittleOAt a s g := by
  intro ε hε
  exact ((hr ε hε).and (hrs.and hfg)).mono fun x hx => by
    simpa only [← hx.2.1, ← hx.2.2] using hx.1

theorem zero_scale_iff : LittleOAt a r 0 ↔ EventuallyAt a (fun x => r x = 0) := by
  constructor
  · intro h
    exact (h 1 zero_lt_one).mono fun x hx => by simpa using hx
  · intro h ε _
    exact h.mono fun x hx => by simp [hx]

theorem mul_bounded (hr : LittleOAt a r f)
    (hb : BigOAt a g 1) : LittleOAt a (g * r) f := by
  apply (hr.exact_mul g).trans_bigO
  obtain ⟨C, hC, hb⟩ := hb
  refine ⟨C, hC, hb.mono fun x hx => ?_⟩
  have hx' : |g x| ≤ C := by simpa using hx
  simpa only [Pi.mul_apply, abs_mul] using
    mul_le_mul_of_nonneg_right hx' (abs_nonneg (f x))

theorem pow (hr : LittleOAt a r f) {n : ℕ} (hn : 0 < n) :
    LittleOAt a (r ^ n) (f ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simpa using hr
    | succ n ih => simpa only [pow_succ] using (ih (by omega)).mul hr

end LittleOAt

namespace BigOAt
variable {a : ℝ} {f g r : ℝ → ℝ}

theorem trans_littleO (hr : BigOAt a r f) (hfg : LittleOAt a f g) :
    LittleOAt a r g := by
  obtain ⟨C, hC, hr⟩ := hr
  intro ε hε
  exact (hr.and (hfg (ε / C) (by positivity))).mono fun x hx => by
    calc
      |r x| ≤ C * |f x| := hx.1
      _ ≤ C * ((ε / C) * |g x|) :=
        mul_le_mul_of_nonneg_left hx.2 (le_of_lt hC)
      _ = ε * |g x| := by field_simp

end BigOAt
