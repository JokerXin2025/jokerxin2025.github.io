/-
    «Calculus_21».Limit.Continuity.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Continuity.Defs


open Calculus_21

/-! # Elementary Functions' Continuity -/

section
variable (f : RFunction) {x₀ : ℝ}

/-
private lemma isContinuousAt_abs_lemma
    (h_dom : ∃ δ > 0, Nbho x₀ δ ⊆ f.domain)
    (h_bound : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Nbhd x₀ δ, |f x - f x₀| < ε)
  : f.isContinuousAt x₀
:= sorry /-by
  obtain ⟨δ, hδ, h_dom⟩ := h_dom
  refine ⟨h_dom ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · script_exists δ with hδ
    intro _ h_x
    exact h_dom (Nbhd_subset_Nbho h_x)
  · intro ε h_ε
    rcases h_bound ε h_ε with ⟨δ, hδ, h⟩
    script_exists δ with hδ
    intro x h_x
    rw [Nbho_abs]
    exact h x h_x-/

private lemma isLeftContinuousAt_abs_lemma
    (h_dom : ∃ δ > 0, Ioc (x₀ - δ) x₀ ⊆ f.domain)
    (h_bound : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo (x₀ - δ) x₀, |f x - f x₀| < ε)
  : f.isLeftContinuousAt x₀
:= sorry /-by
  obtain ⟨δ, hδ, h_dom⟩ := h_dom
  refine ⟨h_dom ⟨by linarith, le_rfl⟩, ?_, ?_⟩
  · script_exists δ with hδ
    intro _ h_x
    exact h_dom ⟨h_x.1, h_x.2.le⟩
  · intro ε h_ε
    rcases h_bound ε h_ε with ⟨δ, hδ, h⟩
    script_exists δ with hδ
    intro x h_x
    rw [Nbho_abs]
    exact h x h_x-/

private lemma isRightContinuousAt_abs_lemma
    (h_dom : ∃ δ > 0, Ico x₀ (x₀ + δ) ⊆ f.domain)
    (h_bound : ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo x₀ (x₀ + δ), |f x - f x₀| < ε)
  : f.isRightContinuousAt x₀
:= sorry /-by
  obtain ⟨δ, hδ, h_dom⟩ := h_dom
  refine ⟨h_dom ⟨le_rfl, by linarith⟩, ?_, ?_⟩
  · script_exists δ with hδ
    intro _ h_x
    exact h_dom ⟨h_x.1.le, h_x.2⟩
  · intro ε h_ε
    rcases h_bound ε h_ε with ⟨δ, hδ, h⟩
    script_exists δ with hδ
    intro x h_x
    rw [Nbho_abs]
    exact h x h_x-/
-/

macro "prove_continuity" : tactic => `(tactic|
  first
  | apply isContinuousAt_abs_lemma
  | apply isLeftContinuousAt_abs_lemma
  | apply isRightContinuousAt_abs_lemma
)

end

private lemma inv_mem_Ioo_of_lt_neg_one {x : ℝ} (h_x : x < -1) :
    x⁻¹ ∈ Ioo (-1) 1 := sorry /-by
  have h_xneg : x < 0 := by linarith
  have hinvneg : x⁻¹ < 0 := inv_neg''.mpr h_xneg
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  constructor <;> nlinarith-/

private lemma inv_mem_Ioo_of_one_lt {x : ℝ} (h_x : 1 < x) :
    x⁻¹ ∈ Ioo (-1) 1 := sorry /-by
  have h_xpos : 0 < x := by linarith
  have hinvpos : 0 < x⁻¹ := inv_pos.mpr h_xpos
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  constructor <;> nlinarith-/

private lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := sorry /-by
  have ht_low : -(1 / 2) ≤ t := calc
    -(1 / 2) ≤ -|t| := neg_le_neg ht
    _             ≤ t    := neg_abs_le t
  have ht_high : t ≤ 1 / 2 := calc
    t ≤ |t|   := le_abs_self t
    _ ≤ 1 / 2 := ht
  have hpos : 0 < 1 + t := by linarith
  by_cases htn : 0 ≤ t
  · have hlog_nonneg : 0 ≤ log (1 + t) := by
      rw [← log_one]
      exact log_le_log zero_lt_one (by linarith)
    rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg htn]
    have h_log_upper : log (1 + t) ≤ (1 + t) - 1 :=
      log_le_sub_one_of_pos hpos
    sorry
  · have htneg : t < 0 := lt_of_not_ge htn
    have hlog_nonpos : log (1 + t) ≤ 0 := by
      rw [← log_one]
      exact log_le_log hpos (by linarith)
    rw [abs_of_nonpos hlog_nonpos, abs_of_neg htneg]
    have h_log_lower : 1 - (1 + t)⁻¹ ≤ log (1 + t) :=
      one_sub_inv_le_log_of_pos hpos
    have hden : 1 / 2 ≤ 1 + t := by linarith
    have hfrac : -t / (1 + t) ≤ 2 * (-t) := by
      apply (div_le_iff₀ hpos).2
      nlinarith
    have hid : -(log (1 + t)) ≤ -t / (1 + t) := by
      calc
        -(log (1 + t)) ≤ -(1 - (1 + t)⁻¹) := neg_le_neg h_log_lower
        _ = -t / (1 + t) := by field
    linarith-/

/-- Const RFunction's Continuity -/
theorem Continuity.const (C : ℝ)
  : (Const C).isContinuous
:= sorry /-by
  intro _ h_x₀
  unfold isContinuousAt FuncLimit
  refine ⟨h_x₀, ?_⟩
  constructor
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε _
    script_exists 1 with zero_lt_one
    intro _ _
    change C ∈ Nbho C ε
    constructor <;> linarith-/

/-- Ident RFunction's Continuity -/
theorem Continuity.ident
  : Ident.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  unfold isContinuousAt FuncLimit
  refine ⟨h_x₀, ?_⟩
  constructor
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    script_exists ε with h_ε
    intro x h_x
    change x ∈ Nbho x₀ ε
    exact Nbhd_subset_Nbho h_x-/

/-- Absolute Value RFunction's Continuity -/
theorem Continuity.abs
  : Abs.isContinuous
:= sorry /-by
  intro x₀ _
  prove_continuity
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    script_exists ε with h_ε
    intro x h_x
    calc
      |(|x| - |x₀|)|  ≤ |x - x₀|
                        := abs_abs_sub_abs_le x x₀
      _               < ε
                        := (Nbho_abs x).mp (Nbhd_subset_Nbho h_x)-/

/-- Square Root RFunction's Continuity for `x > 0` -/
theorem Continuity.sqrt
  : ∀ x > 0, Sqrt.isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  prove_continuity
  · script_exists x₀ / 2 with half_pos h_x₀
    intro x h_x
    change 0 ≤ x
    linarith [h_x.1]
  · intro ε h_ε
    let δ := min (x₀ / 2) (ε * √x₀)
    have hsqrt : √x₀ > 0 := by positivity
    have hδ : 0 < δ := lt_min (half_pos h_x₀) (mul_pos h_ε hsqrt)
    script_exists δ with hδ
    intro x h_x
    have h_dist_δ : |x - x₀| < δ := infer
      x ∈ Nbhd x₀ δ ⇒ x ∈ Nbho x₀ δ
                      := Nbhd_subset_Nbho h_x
                    ⇒ |x - x₀| < δ
                      := (Nbho_abs x).mp ?_
    have h_dist_half : |x - x₀| < x₀ / 2 := calc
      |x - x₀| < δ      := h_dist_δ
      _         ≤ x₀ / 2 := min_le_left _ _
    have h_xpos : 0 < x := by
      rw [abs_lt] at h_dist_half
      linarith
    have hsum : √x + √x₀ > 0 := by positivity
    have hfactor : (√x - √x₀) * (√x + √x₀) = x - x₀ := by
      have h_x_sq : √x * √x = x := mul_self_sqrt h_xpos.le
      have h_x₀_sq : √x₀ * √x₀ = x₀ := mul_self_sqrt h_x₀.le
      nlinarith
    change |√x - √x₀| < ε
    calc
      |√x - √x₀| = |x - x₀| / |√x + √x₀| := by
        apply (eq_div_iff (abs_ne_zero.mpr hsum.ne')).2
        rw [← abs_mul, hfactor]
      _ ≤ |x - x₀| / √x₀ := by
        rw [abs_of_pos hsum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hsqrt
          (by linarith [sqrt_nonneg x])
      _ < (ε * √x₀) / √x₀ := by
        gcongr
        calc
          |x - x₀| < δ        := h_dist_δ
          _         ≤ ε * √x₀ := min_le_right _ _
      _ = ε := by field-/

/-- Square Root RFunction's Right Continuity at `0` -/
theorem RightContinuity.sqrt_0
  : Sqrt.isRightContinuousAt 0
:= sorry /-by
  prove_continuity
  · script_exists 1 with zero_lt_one
    intro x h_x
    exact h_x.1
  · intro ε h_ε
    script_exists ε ^ 2 with sq_pos_of_pos h_ε
    intro x h_x
    simp only [Sqrt, sqrt_zero, sub_zero, abs_of_nonneg (sqrt_nonneg x)]
    exact (sqrt_lt' h_ε).2 (by simpa using h_x.2)-/

/-- Power RFunction's Right Continuity at `0` -/
theorem RightContinuity.power_0
    (a : {x // x > 0})
  : (Power a).isRightContinuousAt 0
:= sorry /-by
  prove_continuity
  · script_exists 1 with zero_lt_one
    simp only [zero_add, Power, gt_iff_lt, h_a, ↓reduceIte]
    intro x h_x
    exact h_x.1
  · intro ε h_ε
    let δ := ε ^ a⁻¹
    have hδ : 0 < δ := rpow_pos_of_pos h_ε _
    script_exists δ with hδ
    intro x h_x
    simp only [Power, if_pos h_a]
    change |x ^ a - 0 ^ a| < ε
    rw [zero_rpow h_a.ne', sub_zero,
      abs_of_nonneg (rpow_nonneg h_x.1.le _)]
    calc
      x ^ a < δ ^ a := rpow_lt_rpow h_x.1.le (by simpa using h_x.2) h_a
      _ = ε := rpow_inv_rpow h_ε.le h_a.ne'-/

/-- Natural Exponential RFunction's Continuity -/
theorem Continuity.exp
  : Exp.isContinuous
:= sorry /-by
  intro x₀ _
  prove_continuity
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    let δ := min 1 (ε / (2 * exp x₀))
    script_exists δ with by positivity
    intro x h_x
    have h_dist_δ : |x - x₀| < δ := infer
      x ∈ Nbhd x₀ δ  => x ∈ Nbho x₀ δ
                        := Nbhd_subset_Nbho h_x
                     => |x - x₀| < δ
                        := (Nbho_abs x).mp ?_
    have h_dist_1 : |x - x₀| < 1 := calc
        |x - x₀|  < δ := h_dist_δ
        _         ≤ 1 := by apply min_le_left
    calc
      |exp x - exp x₀|  = |exp x₀ * (exp (x - x₀) - 1)|
                          := by rw [mul_sub, mul_one, ← exp_add]; congr 2; ring_nf
      _                 = exp x₀ * |exp (x - x₀) - 1|
                          := by rw [abs_mul, abs_of_pos (exp_pos _)]
      _                 ≤ exp x₀ * (2 * |x - x₀|)
                          := by
                            apply mul_le_mul_of_nonneg_left
                            · apply abs_exp_sub_one_le
                              exact le_of_lt h_dist_1
                            · positivity
      _                 < exp x₀ * (2 * δ)
                          := by gcongr
      _                 ≤ exp x₀ * (2 * (ε / (2 * exp x₀)))
                          := by gcongr; apply min_le_right
      _                 = ε
                          := by field-/

/-- Exponential RFunction's Continuity -/
theorem Continuity.expow
    (a : {x // x > 0})
  : (Expb a).isContinuous
:= sorry /-by
  intro x₀ _
  rw [← Expow_eq h_a]
  infer
          isContinuousAt (Const (ln a)) x₀
       => isContinuousAt (Const (ln a) * Ident) x₀
          := Mul (Continuity.Constant x₀ (mem_univ _))
            (Continuity.Identity x₀ (mem_univ x₀))
       => isContinuousAt (Exp ⊙ (Const (ln a) * Ident)) x₀
          := Comp (Continuity.Exp (ln a * x₀) (mem_univ _)) ?_-/

/-- Natural Logarithm RFunction's Continuity -/
theorem Continuity.ln
  : Log.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  change 0 < x₀ at h_x₀
  prove_continuity
  · script_exists x₀ / 2 with half_pos h_x₀
    intro x h_x
    change x > 0
    linarith [h_x.1]
  · intro ε h_ε
    let δ := min (x₀ / 2) (ε * x₀ / 2)
    have hδ : 0 < δ := by positivity
    script_exists δ with hδ
    intro x h_x
    have h_dist_δ : |x - x₀| < δ := infer
      x ∈ Nbhd x₀ δ  => x ∈ Nbho x₀ δ
                        := Nbhd_subset_Nbho h_x
                     => |x - x₀| < δ
                        := (Nbho_abs x).mp ?_
    have h_dist_half : |x - x₀| < x₀ / 2 := calc
      |x - x₀| < δ       := h_dist_δ
      _         ≤ x₀ / 2 := min_le_left _ _
    have h_xpos : 0 < x := by
      rw [abs_lt] at h_dist_half
      linarith
    let t := (x - x₀) / x₀
    have ht : |t| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos h_x₀]
      apply (div_le_iff₀ h_x₀).2
      linarith [h_dist_half]
    have h_log_bound : |ln (1 + t)| ≤ 2 * |t| :=
      abs_log_one_add_le ht
    have hform : ln x - ln x₀ = ln (1 + t) := by
      change Real.log x - Real.log x₀ = Real.log (1 + t)
      rw [← log_div h_xpos.ne' h_x₀.ne']
      congr 1
      field
    change |ln x - ln x₀| < ε
    rw [hform]
    calc
      |ln (1 + t)| ≤ 2 * |t| := h_log_bound
      _ = 2 * |x - x₀| / x₀ := by
        rw [abs_div, abs_of_pos h_x₀]
        ring
      _ < 2 * (ε * x₀ / 2) / x₀ := by
        gcongr
        calc
          |x - x₀| < δ            := h_dist_δ
          _         ≤ ε * x₀ / 2 := min_le_right _ _
      _ = ε := by field-/

/-- Logarithm RFunction's Continuity -/
theorem Continuity.log
    (b : {x // x > 0 ∧ x ≠ 1})
  : (Logb b).isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Log_eq h_a.1 h_a.2]
  apply Div
  · exact Continuity.Ln x₀ h_x₀
  · exact Continuity.Constant x₀ (mem_univ _)
  · change Real.log a ≠ 0
    rw [log_ne_zero]
    grind only-/

/-- Power RFunction's Continuity for `x > 0` -/
theorem Continuity.power
    (a : {x // x > 0})
  : ∀ x > 0, (Power a).isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  have hcomp : (Exp ⊙ (Ln * Const a)).isContinuousAt x₀ :=
    infer
            Ln.isContinuousAt x₀
         => (Ln * Const a).isContinuousAt x₀
            := Mul (Continuity.Ln _ h_x₀)
              (Continuity.Constant x₀ (mem_univ _))
         => (Exp ⊙ (Ln * Const a)).isContinuousAt x₀
            := Comp (Continuity.Exp (ln x₀ * a) (mem_univ _)) ?_
  apply Continuity.Congr hcomp
  script_exists x₀ / 2 with half_pos h_x₀
  constructor
  · intro x h_x
    have h_xpos : 0 < x := by
      rw [Nbho_abs, abs_lt] at h_x
      linarith
    unfold Power
    split
    · exact h_xpos.le
    · exact h_xpos
  · intro x h_x
    have h_xpos : 0 < x := by
      rw [Nbho_abs, abs_lt] at h_x
      linarith
    simp only [Function_Comp, Exp, Ln, Const, Function.comp_apply, Power]
    split <;> exact (rpow_def_of_pos h_xpos a).symm-/

/-- Sine RFunction's Continuity -/
theorem Continuity.sin
  : Sin.isContinuous
:= sorry /-by
  intro x₀ _
  prove_continuity
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    script_exists ε with h_ε
    intro x h_x
    calc
      |sin x - sin x₀|  ≤ |x - x₀|
                          := abs_sin_sub_sin_le _ _
      _                 < ε
                          := (Nbho_abs _).mp (Nbhd_subset_Nbho h_x)-/

/-- Cosine RFunction's Continuity -/
theorem Continuity.cos
  : Cos.isContinuous
:= sorry /-by
  intro x₀ _
  prove_continuity
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    script_exists ε with h_ε
    intro x h_x
    calc
      |cos x - cos x₀|  ≤ |x - x₀|
                          := abs_cos_sub_cos_le _ _
      _                 < ε
                          := (Nbho_abs _).mp (Nbhd_subset_Nbho h_x)-/

/-- Tangent RFunction's Continuity -/
theorem Continuity.tan
  : Tan.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Tan_eq]
  apply Div
  · exact Continuity.Sin x₀ (mem_univ _)
  · exact Continuity.Cos x₀ (mem_univ _)
  · exact h_x₀-/

/-- Cotangent RFunction's Continuity -/
theorem Continuity.cot
  : Cot.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Cot_eq]
  apply Div
  · exact Continuity.Cos x₀ (mem_univ _)
  · exact Continuity.Sin x₀ (mem_univ _)
  · exact h_x₀-/

/-- Secant RFunction's Continuity -/
theorem Continuity.sec
  : Sec.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Sec_eq]
  apply Div
  · exact Continuity.Constant x₀ (mem_univ _)
  · exact Continuity.Cos x₀ (mem_univ _)
  · exact h_x₀-/

/-- Cosecant RFunction's Continuity -/
theorem Continuity.csc
  : Csc.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Csc_eq]
  apply Div
  · exact Continuity.Constant x₀ (mem_univ _)
  · exact Continuity.Sin x₀ (mem_univ _)
  · exact h_x₀-/

/-- Hyp-Sine RFunction's Continuity -/
theorem Continuity.sinh
  : Sinh.isContinuous
:= sorry /-by
  intro x₀ _
  rw [← Sinh_eq]
  infer
          Ident.isContinuousAt x₀
       => (-Ident).isContinuousAt x₀
          := Neg (Continuity.Identity x₀ (mem_univ _))
       => (Exp ⊙ (-Ident)).isContinuousAt x₀
          := Comp (Continuity.Exp (-x₀) (mem_univ _)) ?_
       => (Exp - Exp ⊙ (-Ident)).isContinuousAt x₀
          := Sub (Continuity.Exp x₀ (mem_univ _)) ?_
       => ((2 : ℝ)⁻¹ • (Exp - Exp ⊙ (-Ident))).isContinuousAt x₀
          := SMul ?_-/

/-- Hyp-Cosine RFunction's Continuity -/
theorem Continuity.cosh
  : Cosh.isContinuous
:= sorry /-by
  intro x₀ _
  rw [← Cosh_eq]
  infer
          Ident.isContinuousAt x₀
       => (-Ident).isContinuousAt x₀
          := Neg (Continuity.Identity x₀ (mem_univ _))
       => (Exp ⊙ (-Ident)).isContinuousAt x₀
          := Comp (Continuity.Exp (-x₀) (mem_univ _)) ?_
       => (Exp + Exp ⊙ (-Ident)).isContinuousAt x₀
          := Add (Continuity.Exp x₀ (mem_univ _)) ?_
       => ((2 : ℝ)⁻¹ • (Exp + Exp ⊙ (-Ident))).isContinuousAt x₀
          := SMul ?_-/

/-- Hyp-Tangent RFunction's Continuity -/
theorem Continuity.tanh
  : Tanh.isContinuous
:= sorry /-by
  intro x₀ _
  rw [← Tanh_eq]
  apply Div
  · exact Continuity.Sinh x₀ (mem_univ _)
  · exact Continuity.Cosh x₀ (mem_univ _)
  · linarith! [cosh_pos x₀]-/

/-- Hyp-Cotangent RFunction's Continuity -/
theorem Continuity.coth
  : Coth.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Coth_eq]
  apply Div
  · exact Continuity.Constant x₀ (mem_univ _)
  · exact Continuity.Tanh x₀ (mem_univ _)
  · exact Tanh_ne_zero_iff.mpr h_x₀-/

/-- Hyp-Secant RFunction's Continuity -/
theorem Continuity.sech
  : Sech.isContinuous
:= sorry /-by
  intro x₀ _
  rw [← Sech_eq]
  apply Div
  · exact Continuity.Constant x₀ (mem_univ _)
  · exact Continuity.Cosh x₀ (mem_univ _)
  · linarith! [cosh_pos x₀]-/

/-- Hyp-Cosecant RFunction's Continuity -/
theorem Continuity.csch
  : Csch.isContinuous
:= sorry /-by
  intro x₀ h_x₀
  rw [← Csch_eq]
  apply Div
  · exact Continuity.Constant x₀ (mem_univ _)
  · exact Continuity.Sinh x₀ (mem_univ _)
  · exact Sinh_ne_zero_iff.mpr h_x₀-/

/-- Arc-Sine RFunction's Continuity for `x > -1 ∧ x < 1` -/
theorem Continuity.arcsin
  : ∀ x ∈ Ioo (-1) 1, Arcsin.isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  let α := arcsin x₀
  have hαlo : -(π / 2) < α := neg_pi_div_two_lt_arcsin.mpr h_x₀.1
  have hαhi : α < π / 2 := arcsin_lt_pi_div_two.mpr h_x₀.2
  prove_continuity
  · let δ := min ((x₀ + 1) / 2) ((1 - x₀) / 2)
    have hδ : 0 < δ := lt_min (by linarith [h_x₀.1]) (by linarith [h_x₀.2])
    script_exists δ with hδ
    intro x h_x
    have h_dist : |x - x₀| < δ := (Nbho_abs x).mp h_x
    rw [abs_lt] at h_dist
    exact ⟨by linarith [min_le_left ((x₀ + 1) / 2) ((1 - x₀) / 2)],
      by linarith [min_le_right ((x₀ + 1) / 2) ((1 - x₀) / 2)]⟩
  · intro ε h_ε
    let η := min (ε / 2) (min ((α + π / 2) / 2) ((π / 2 - α) / 2))
    have hη : 0 < η := lt_min (half_pos h_ε)
      (lt_min (by linarith) (by linarith))
    have hηε : η < ε := calc
      η ≤ ε / 2 := min_le_left _ _
      _ < ε     := half_lt_self h_ε
    have hη_left : η ≤ (α + π / 2) / 2 := calc
      η ≤ min ((α + π / 2) / 2) ((π / 2 - α) / 2) := min_le_right _ _
      _ ≤ (α + π / 2) / 2 := min_le_left _ _
    have hη_right : η ≤ (π / 2 - α) / 2 := calc
      η ≤ min ((α + π / 2) / 2) ((π / 2 - α) / 2) := min_le_right _ _
      _ ≤ (π / 2 - α) / 2 := min_le_right _ _
    have hlo_mem : α - η ∈ Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    have hhi_mem : α + η ∈ Icc (-(π / 2)) (π / 2) := by
      constructor <;> linarith
    have hsinα : sin α = x₀ := sin_arcsin h_x₀.1.le h_x₀.2.le
    have hlo : sin (α - η) < x₀ := by
      rw [← hsinα]
      exact strictMonoOn_sin hlo_mem (arcsin_mem_Icc x₀) (by linarith)
    have hhi : x₀ < sin (α + η) := by
      rw [← hsinα]
      exact strictMonoOn_sin (arcsin_mem_Icc x₀) hhi_mem (by linarith)
    let δ := min (x₀ - sin (α - η)) (sin (α + η) - x₀)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
    script_exists δ with hδ
    intro x h_x
    have h_dist_δ : |x - x₀| < δ := infer
      x ∈ Nbhd x₀ δ ⇒ x ∈ Nbho x₀ δ
                      := Nbhd_subset_Nbho h_x
                    ⇒ |x - x₀| < δ
                      := (Nbho_abs x).mp ?_
    rw [abs_lt] at h_dist_δ
    have h_xlo : sin (α - η) < x := by
      linarith [min_le_left (x₀ - sin (α - η)) (sin (α + η) - x₀)]
    have h_xhi : x < sin (α + η) := by
      linarith [min_le_right (x₀ - sin (α - η)) (sin (α + η) - x₀)]
    have harclo : α - η < arcsin x := by
      rw [← arcsin_sin hlo_mem.1 hlo_mem.2]
      exact arcsin_lt_arcsin (neg_one_le_sin _) h_xlo
        (le_trans (le_of_lt h_xhi) (sin_le_one _))
    have harchi : arcsin x < α + η := by
      rw [← arcsin_sin hhi_mem.1 hhi_mem.2]
      exact arcsin_lt_arcsin
        (le_trans (neg_one_le_sin _) (le_of_lt h_xlo)) h_xhi (sin_le_one _)
    change |arcsin x - arcsin x₀| < ε
    rw [abs_lt]
    constructor <;> linarith-/

/-- Arc-Sine RFunction's Right Continuity at `-1` -/
theorem RightContinuity.arcsin_neg1
  : Arcsin.isRightContinuousAt (-1)
:= sorry /-by
  prove_continuity
  · script_exists 2 with by norm_num
    intro x h_x
    change -1 ≤ x ∧ x ≤ 1
    constructor <;> norm_num at h_x ⊢ <;> linarith
  · intro ε h_ε
    let η := min (ε / 2) (π / 4)
    have hη : 0 < η := lt_min (half_pos h_ε) (by positivity)
    have hηε : η < ε := calc
      η ≤ ε / 2 := min_le_left _ _
      _ < ε     := half_lt_self h_ε
    have hangle : -(π / 2) + η ∈ Icc (-(π / 2)) (π / 2) := by
      constructor
      · linarith
      · have hη_pi : η ≤ π / 4 := min_le_right _ _
        linarith [pi_pos]
    let δ := sin (-(π / 2) + η) + 1
    have hδ : 0 < δ := by
      have hmono : sin (-(π / 2)) < sin (-(π / 2) + η) := strictMonoOn_sin
        ⟨le_rfl, by linarith [pi_pos]⟩ hangle (by linarith)
      rw [sin_neg, sin_pi_div_two] at hmono
      linarith
    script_exists δ with hδ
    intro x h_x
    have h_xhi : x < sin (-(π / 2) + η) := by
      norm_num at h_x ⊢
      linarith
    have h_xlo : -1 < x := h_x.1
    have harclo : -(π / 2) < arcsin x :=
      neg_pi_div_two_lt_arcsin.mpr h_xlo
    have harchi : arcsin x < -(π / 2) + η := by
      rw [← arcsin_sin hangle.1 hangle.2]
      exact arcsin_lt_arcsin (by linarith) h_xhi (sin_le_one _)
    change |arcsin x - arcsin (-1)| < ε
    rw [arcsin_neg_one, abs_lt]
    constructor <;> linarith-/

/-- Arc-Sine RFunction's Left Continuity at `1` -/
theorem LeftContinuity.arcsin_1
  : Arcsin.isLeftContinuousAt 1
:= sorry /-by
  prove_continuity
  · script_exists 2 with zero_lt_two
    intro x h_x
    change -1 ≤ x ∧ x ≤ 1
    constructor <;> norm_num at h_x ⊢ <;> linarith
  · intro ε h_ε
    let η := min (ε / 2) (π / 4)
    have h_η : η > 0 := by positivity
    have h_η_le_ε : η < ε := calc
      η ≤ ε / 2
          := min_le_left _ _
      _ < ε
          := half_lt_self h_ε
    have hangle : π / 2 - η ∈ Icc (-(π / 2)) (π / 2) := by
      constructor
      · linarith [min_le_right (ε / 2) (π / 4)]
      · linarith
    let δ := 1 - sin (π / 2 - η)
    have h_δ : δ > 0 := by
      dsimp [δ]
      rw [← sin_pi_div_two]
      exact sub_pos.mpr (strictMonoOn_sin hangle
        ⟨by linarith [pi_pos], le_rfl⟩ (by linarith))
    script_exists δ with h_δ
    intro x h_x
    have h_xhi : x < 1 := h_x.2
    have harclo : π / 2 - η < arcsin x := by
      rw [← arcsin_sin hangle.1 hangle.2]
      apply arcsin_lt_arcsin
      · exact neg_one_le_sin _
      · norm_num at h_x ⊢
        linarith
      · linarith
    have harchi : arcsin x < π / 2 := arcsin_lt_pi_div_two.mpr h_xhi
    change |arcsin x - arcsin 1| < ε
    rw [arcsin_one, abs_lt]
    constructor <;> linarith-/

/-- Arc-Cosine RFunction's Continuity for `x > -1 ∧ x < 1` -/
theorem Continuity.arccos
  : ∀ x ∈ Ioo (-1) 1, Arccos.isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  have hsub : (Const (π / 2) - Arcsin).isContinuousAt x₀ := by
    apply Sub
    · exact Continuity.Constant _ (mem_univ _)
    · exact Continuity.Arcsin _ h_x₀
  rw [← Arccos_eq]
  exact hsub-/

/-- Arc-Cosine RFunction's Right Continuity at `-1` -/
theorem RightContinuity.arccos_neg1
  : Arccos.isRightContinuousAt (-1)
:= sorry /-by
  refine ⟨by norm_num [Arccos], ?_⟩
  have h_arcsin_right := RightContinuity.Arcsin_neg1.2
  refine ⟨h_arcsin_right.1, ?_⟩
  intro ε h_ε
  rcases h_arcsin_right.2 ε h_ε with ⟨δ, hδ, hlim⟩
  script_exists δ with hδ
  intro x h_x
  have h_arcsin_nbho := hlim x h_x
  rw [Nbho_abs] at h_arcsin_nbho ⊢
  change |arccos x - arccos (-1)| < ε
  rw [arccos_eq_pi_div_two_sub_arcsin,
    arccos_eq_pi_div_two_sub_arcsin]
  have heq : π / 2 - arcsin x - (π / 2 - arcsin (-1)) =
      -(arcsin x - arcsin (-1)) := by ring
  rw [heq, abs_neg]
  change |arcsin x - arcsin (-1)| < ε
  exact h_arcsin_nbho-/

/-- Arc-Cosine RFunction's Left Continuity at `1` -/
theorem LeftContinuity.arccos_1
  : Arccos.isLeftContinuousAt 1
:= sorry /-by
  refine ⟨by norm_num [Arccos], ?_⟩
  have h_arcsin_left := LeftContinuity.Arcsin_1.2
  refine ⟨h_arcsin_left.1, ?_⟩
  intro ε h_ε
  rcases h_arcsin_left.2 ε h_ε with ⟨δ, hδ, hlim⟩
  script_exists δ with hδ
  intro x h_x
  have h_arcsin_nbho := hlim x h_x
  rw [Nbho_abs] at h_arcsin_nbho ⊢
  change |arccos x - arccos 1| < ε
  rw [arccos_eq_pi_div_two_sub_arcsin,
    arccos_eq_pi_div_two_sub_arcsin]
  have heq : π / 2 - arcsin x - (π / 2 - arcsin 1) =
      -(arcsin x - arcsin 1) := by ring
  rw [heq, abs_neg]
  change |arcsin x - arcsin 1| < ε
  exact h_arcsin_nbho-/

/-- Arc-Tangent RFunction's Continuity -/
theorem Continuity.arctan
  : Arctan.isContinuous
:= sorry /-by
  intro x₀ _
  let α := arctan x₀
  have hα : α ∈ Ioo (-(π / 2)) (π / 2) := by
    simpa [α] using arctan_mem_Ioo x₀
  prove_continuity
  · script_exists 1 with zero_lt_one
    exact subset_univ _
  · intro ε h_ε
    let η := min (ε / 2)
      (min ((α + π / 2) / 2) ((π / 2 - α) / 2))
    have hη : 0 < η := lt_min (half_pos h_ε)
      (lt_min (by linarith [hα.1]) (by linarith [hα.2]))
    have hη_left : η ≤ (α + π / 2) / 2 := calc
      η ≤ min ((α + π / 2) / 2) ((π / 2 - α) / 2) := min_le_right _ _
      _ ≤ (α + π / 2) / 2 := min_le_left _ _
    have hη_right : η ≤ (π / 2 - α) / 2 := calc
      η ≤ min ((α + π / 2) / 2) ((π / 2 - α) / 2) := min_le_right _ _
      _ ≤ (π / 2 - α) / 2 := min_le_right _ _
    have hlo : -(π / 2) < α - η := by linarith
    have hhi : α + η < π / 2 := by linarith
    have htanlo : tan (α - η) < x₀ := by
      rw [← tan_arctan x₀]
      exact tan_lt_tan_of_lt_of_lt_pi_div_two hlo hα.2 (by linarith)
    have htanhi : x₀ < tan (α + η) := by
      rw [← tan_arctan x₀]
      exact tan_lt_tan_of_lt_of_lt_pi_div_two hα.1 hhi (by linarith)
    let δ := min (x₀ - tan (α - η)) (tan (α + η) - x₀)
    have hδ : 0 < δ := lt_min (sub_pos.mpr htanlo) (sub_pos.mpr htanhi)
    script_exists δ with hδ
    intro x h_x
    have h_dist_δ : |x - x₀| < δ := infer
      x ∈ Nbhd x₀ δ ⇒ x ∈ Nbho x₀ δ
                      := Nbhd_subset_Nbho h_x
                    ⇒ |x - x₀| < δ
                      := (Nbho_abs x).mp ?_
    rw [abs_lt] at h_dist_δ
    have h_xlo : tan (α - η) < x := by
      linarith [min_le_left (x₀ - tan (α - η)) (tan (α + η) - x₀)]
    have h_xhi : x < tan (α + η) := by
      linarith [min_le_right (x₀ - tan (α - η)) (tan (α + η) - x₀)]
    have harclo : α - η < arctan x := by
      rw [← arctan_tan hlo (by linarith)]
      exact (arctan_lt_arctan_iff).2 h_xlo
    have harchi : arctan x < α + η := by
      rw [← arctan_tan (by linarith) hhi]
      exact (arctan_lt_arctan_iff).2 h_xhi
    change |arctan x - arctan x₀| < ε
    rw [abs_lt]
    have hηε : η < ε := calc
      η ≤ ε / 2 := min_le_left _ _
      _ < ε     := half_lt_self h_ε
    constructor <;> linarith-/

/-- Arc-Cotangent RFunction's Continuity -/
theorem Continuity.arccot
  : Arccot.isContinuous
:= sorry /-by
  intro x₀ _
  have hc : (Const (π / 2)).isContinuousAt x₀ :=
    Continuity.Constant _ (mem_univ _)
  have hsub : (Const (π / 2) - Arctan).isContinuousAt x₀ :=
    Sub hc (Continuity.Arctan x₀ (mem_univ _))
  rw [← Arccot_eq]
  exact hsub-/

/-- Arc-Secant RFunction's Continuity for `x < -1 ∨ x > 1` -/
theorem Continuity.arcsec
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, Arcsec.isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  rcases h_x₀ with h_x₀ | h_x₀
  · change x₀ < -1 at h_x₀
    have h_x₀_ne : x₀ ≠ 0 := by linarith
    have hcomp : (Arccos ⊙ Ident⁻¹).isContinuousAt x₀ :=
      infer
              Ident.isContinuousAt x₀
           => Ident⁻¹.isContinuousAt x₀
              := ⟨⟨(Continuity.Identity x₀ (mem_univ _)).1, h_x₀_ne⟩,
            FuncLimit.Inv h_x₀_ne (Continuity.Identity x₀ (mem_univ _)).2⟩
           => (Arccos ⊙ Ident⁻¹).isContinuousAt x₀
              := Comp (Continuity.Arccos x₀⁻¹ (inv_mem_Ioo_of_lt_neg_one h_x₀)) ?_
    rw [← Arcsec_eq]
    exact hcomp
  · change 1 < x₀ at h_x₀
    have h_x₀_ne : x₀ ≠ 0 := by linarith
    have hcomp : (Arccos ⊙ Ident⁻¹).isContinuousAt x₀ :=
      infer
              Ident.isContinuousAt x₀
           => Ident⁻¹.isContinuousAt x₀
              := ⟨⟨(Continuity.Identity x₀ (mem_univ _)).1, h_x₀_ne⟩,
              FuncLimit.Inv h_x₀_ne (Continuity.Identity x₀ (mem_univ _)).2⟩
           => (Arccos ⊙ Ident⁻¹).isContinuousAt x₀
              := Comp (Continuity.Arccos x₀⁻¹ (inv_mem_Ioo_of_one_lt h_x₀)) ?_
    rw [← Arcsec_eq]
    exact hcomp-/

/-- Arc-Secant RFunction's Left Continuity at `-1` -/
theorem LeftContinuity.arcsec_neg1
  : Arcsec.isLeftContinuousAt (-1)
:= sorry /-by
  refine ⟨by norm_num [Arcsec], ?_⟩
  have h_arccos_right := RightContinuity.Arccos_neg1.2
  constructor
  · script_exists 1 with zero_lt_one
    intro x h_x
    left
    exact h_x.2.le
  · intro ε h_ε
    rcases h_arccos_right.2 ε h_ε with ⟨η, hη, hlim⟩
    let δ := min 1 η
    have hδ : 0 < δ := lt_min zero_lt_one hη
    script_exists δ with hδ
    intro x h_x
    have h_xneg : x < 0 := by linarith [h_x.2]
    have h_xinv_lo : -1 < x⁻¹ := by
      have hinvneg : x⁻¹ < 0 := inv_neg''.mpr h_xneg
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith [h_x.2]
    have h_xinv_hi : x⁻¹ < -1 + η := by
      have hinvneg : x⁻¹ < 0 := inv_neg''.mpr h_xneg
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      have hsmall : -(x + 1) < η := by
        norm_num at h_x
        linarith [min_le_right 1 η]
      nlinarith [h_x.2]
    simpa [Arcsec, arcsec, Arccos] using hlim x⁻¹ ⟨h_xinv_lo, h_xinv_hi⟩-/

/-- Arc-Secant RFunction's Right Continuity at `1` -/
theorem RightContinuity.arcsec_1
  : Arcsec.isRightContinuousAt 1
:= sorry /-by
  refine ⟨by norm_num [Arcsec], ?_⟩
  have h_arccos_left := LeftContinuity.Arccos_1.2
  constructor
  · script_exists 1 with zero_lt_one
    intro x h_x
    right
    exact h_x.1.le
  · intro ε h_ε
    rcases h_arccos_left.2 ε h_ε with ⟨η, hη, hlim⟩
    let δ := min 1 η
    have hδ : δ > 0 := by positivity
    script_exists δ with hδ
    intro x h_x
    have h_xpos : x > 0 := by linarith [h_x.1]
    have hinvpos : 0 < x⁻¹ := inv_pos.mpr h_xpos
    have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have h_xinv_hi : x⁻¹ < 1 := by nlinarith [h_x.1]
    have h_xinv_lo : 1 - η < x⁻¹ := by
      have hsmall : x - 1 < η := by
        norm_num at h_x
        linarith [min_le_right 1 η]
      nlinarith [h_x.1]
    simpa [Arcsec, arcsec, Arccos] using hlim x⁻¹ ⟨h_xinv_lo, h_xinv_hi⟩-/

/-- Arc-Cosecant RFunction's Continuity for `x < -1 ∨ x > 1` -/
theorem Continuity.arccsc
  : ∀ x ∈ Iio (-1) ∪ Ioi 1, Arccsc.isContinuousAt x
:= sorry /-by
  intro x₀ h_x₀
  rcases h_x₀ with h_x₀ | h_x₀
  · change x₀ < -1 at h_x₀
    have h_x₀_ne : x₀ ≠ 0 := by linarith
    have hcomp : (Arcsin ⊙ Ident⁻¹).isContinuousAt x₀ :=
      infer
              Ident.isContinuousAt x₀
           => Ident⁻¹.isContinuousAt x₀
              := ⟨⟨(Continuity.Identity x₀ (mem_univ _)).1, h_x₀_ne⟩,
            FuncLimit.Inv h_x₀_ne (Continuity.Identity x₀ (mem_univ _)).2⟩
           => (Arcsin ⊙ Ident⁻¹).isContinuousAt x₀
              := Comp (Continuity.Arcsin x₀⁻¹ (inv_mem_Ioo_of_lt_neg_one h_x₀)) ?_
    rw [← Arccsc_eq]
    exact hcomp
  · change 1 < x₀ at h_x₀
    have h_x₀_ne : x₀ ≠ 0 := by linarith
    have hcomp : (Arcsin ⊙ Ident⁻¹).isContinuousAt x₀ :=
      infer
              Ident.isContinuousAt x₀
           => Ident⁻¹.isContinuousAt x₀
              := ⟨⟨(Continuity.Identity x₀ (mem_univ _)).1, h_x₀_ne⟩,
            FuncLimit.Inv h_x₀_ne (Continuity.Identity x₀ (mem_univ _)).2⟩
           => (Arcsin ⊙ Ident⁻¹).isContinuousAt x₀
              := Comp (Continuity.Arcsin x₀⁻¹ (inv_mem_Ioo_of_one_lt h_x₀)) ?_
    rw [← Arccsc_eq]
    exact hcomp-/

/-- Arc-Cosecant RFunction's Left Continuity at `-1` -/
theorem LeftContinuity.arccsc_neg1
  : Arccsc.isLeftContinuousAt (-1)
:= sorry /-by
  refine ⟨by norm_num [Arccsc], ?_⟩
  have h_arcsin_right := RightContinuity.Arcsin_neg1.2
  constructor
  · script_exists 1 with zero_lt_one
    intro x h_x
    change x ≤ -1 ∨ 1 ≤ x
    left
    exact h_x.2.le
  · intro ε h_ε
    rcases h_arcsin_right.2 ε h_ε with ⟨η, hη, hlim⟩
    let δ := min 1 η
    have hδ : 0 < δ := lt_min zero_lt_one hη
    script_exists δ with hδ
    intro x h_x
    have h_xneg : x < 0 := by linarith [h_x.2]
    have h_xinv_lo : -1 < x⁻¹ := by
      have hinvneg : x⁻¹ < 0 := inv_neg''.mpr h_xneg
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith [h_x.2]
    have h_xinv_hi : x⁻¹ < -1 + η := by
      have hinvneg : x⁻¹ < 0 := inv_neg''.mpr h_xneg
      have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      have hsmall : -(x + 1) < η := by
        norm_num at h_x
        linarith [min_le_right 1 η]
      nlinarith
    simpa [Arccsc, arccsc, Arcsin] using hlim x⁻¹ ⟨h_xinv_lo, h_xinv_hi⟩-/

/-- Arc-Cosecant RFunction's Right Continuity at `1` -/
theorem RightContinuity.arccsc_1
  : Arccsc.isRightContinuousAt 1
:= sorry /-by
  refine ⟨by norm_num [Arccsc], ?_⟩
  have h_arcsin_left := LeftContinuity.Arcsin_1.2
  constructor
  · script_exists 1 with zero_lt_one
    intro x h_x
    right
    exact h_x.1.le
  · intro ε h_ε
    rcases h_arcsin_left.2 ε h_ε with ⟨η, hη, hlim⟩
    let δ := min 1 η
    have hδ : 0 < δ := lt_min zero_lt_one hη
    script_exists δ with hδ
    intro x h_x
    have h_xpos : 0 < x := by linarith [h_x.1]
    have hinvpos : 0 < x⁻¹ := inv_pos.mpr h_xpos
    have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    have h_xinv_hi : x⁻¹ < 1 := by nlinarith [h_x.1]
    have h_xinv_lo : 1 - η < x⁻¹ := by
      have hsmall : x - 1 < η := by
        norm_num at h_x
        linarith [min_le_right 1 η]
      nlinarith [h_x.1]
    simpa [Arccsc, arccsc, Arcsin] using hlim x⁻¹ ⟨h_xinv_lo, h_xinv_hi⟩-/

local macro "deriving_from" rule:tactic : term => do
  let value ← match rule with
  | `(tactic| lim_smul) => `(term| (_ * _ : LimitValue))
  | `(tactic| lim_add) => `(term| (_ + _ : LimitValue))
  | `(tactic| lim_neg) => `(term| (- _ : LimitValue))
  | `(tactic| lim_sub) => `(term| (_ - _ : LimitValue))
  | `(tactic| lim_mul) => `(term| (_ * _ : LimitValue))
  | `(tactic| lim_inv) => `(term| (_⁻¹ : LimitValue))
  | `(tactic| lim_div) => `(term| (_ / _ : LimitValue))
  | _ => Lean.Macro.throwErrorAt rule "unexpected tactic"
  `(term| by
    constructor; intro h; change_to =.
    calc
      _ =. $value := by $rule:tactic
      _ = the _ := by
        try cases_type* And Exists
        repeat rw [AutoFuncLimit.eq]
        repeat rw [AutoLeftLimit.eq]
        repeat rw [AutoRightLimit.eq]
        expr_simp; all_goals trivial
  )

section
variable {f g : RFunction} {x₀ L₁ L₂ : ℝ} {c₁ c₂ : Prop}

instance funclimit_smul {k : ℝ} [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ k * f x) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance funclimit_add [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x + g x) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance funclimit_neg [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ - f x) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance funclimit_sub [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x - g x) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance funclimit_mul [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x * g x) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance funclimit_inv [AutoFuncLimit f x₀ c₁ L₁]
  : AutoFuncLimit (fun x ↦ (f x)⁻¹) x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance funclimit_div [AutoFuncLimit f x₀ c₁ L₁] [AutoFuncLimit g x₀ c₂ L₂]
  : AutoFuncLimit (fun x ↦ f x / g x) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
-- The outer limit must equal its value at the inner limit point.
instance funclimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoFuncLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoFuncLimit (fun x ↦ f (g x)) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= sorry
-/

instance funclimit_const {C : ℝ}
  : AutoFuncLimit (Const C) x₀ True C
:= ⟨fun _ => FuncLimitExprRule.const C⟩

instance funclimit_ident
  : AutoFuncLimit Ident x₀ True x₀
:= ⟨fun _ => FuncLimitExprRule.ident⟩

instance funclimit_abs
  : AutoFuncLimit Abs x₀ True |x₀|
:= ⟨fun _ => FuncLimitExprRule.abs⟩

instance funclimit_sqrt
  : AutoFuncLimit Sqrt x₀ (x₀ > 0) √x₀
:= ⟨FuncLimitExprRule.sqrt⟩

instance funclimit_power {a : ℝ}
  : AutoFuncLimit (Power a) x₀ (a > 0 ∧ x₀ > 0) (x₀ ^ a)
:= ⟨fun h => FuncLimitExprRule.power a h.1 h.2⟩

instance funclimit_exp
  : AutoFuncLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => FuncLimitExprRule.exp⟩

instance funclimit_ewpb {a : ℝ}
  : AutoFuncLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => FuncLimitExprRule.expb a h⟩

instance funclimit_log
  : AutoFuncLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨FuncLimitExprRule.log⟩

instance funclimit_logb {a : ℝ}
  : AutoFuncLimit (Logb a) x₀ (a > 0 ∧ a ≠ 1 ∧ x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => FuncLimitExprRule.logb a ⟨h.1, h.2.1⟩ h.2.2⟩

instance funclimit_sin
  : AutoFuncLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => FuncLimitExprRule.sin⟩

instance funclimit_cos
  : AutoFuncLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => FuncLimitExprRule.cos⟩

instance funclimit_tan
  : AutoFuncLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨FuncLimitExprRule.tan⟩

instance funclimit_cot
  : AutoFuncLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨FuncLimitExprRule.cot⟩

instance funclimit_sec
  : AutoFuncLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨FuncLimitExprRule.sec⟩

instance funclimit_csc
  : AutoFuncLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨FuncLimitExprRule.csc⟩

instance funclimit_sinh
  : AutoFuncLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => FuncLimitExprRule.sinh⟩

instance funclimit_cosh
  : AutoFuncLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => FuncLimitExprRule.cosh⟩

instance funclimit_tanh
  : AutoFuncLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => FuncLimitExprRule.tanh⟩

instance funclimit_coth
  : AutoFuncLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨FuncLimitExprRule.coth⟩

instance funclimit_sech
  : AutoFuncLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => FuncLimitExprRule.sech⟩

instance funclimit_csch
  : AutoFuncLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨FuncLimitExprRule.csch⟩

instance funclimit_arcsin
  : AutoFuncLimit Arcsin x₀ (x₀ > -1 ∧ x₀ < 1) (Real.arcsin x₀)
:= ⟨FuncLimitExprRule.arcsin⟩

instance funclimit_arccos
  : AutoFuncLimit Arccos x₀ (x₀ > -1 ∧ x₀ < 1) (Real.arccos x₀)
:= ⟨FuncLimitExprRule.arccos⟩

instance funclimit_arctan
  : AutoFuncLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => FuncLimitExprRule.arctan⟩

instance funclimit_arccot
  : AutoFuncLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => FuncLimitExprRule.arccot⟩

instance funclimit_arcsec
  : AutoFuncLimit Arcsec x₀ (x₀ < -1 ∨ x₀ > 1) (Real.arcsec x₀)
:= ⟨FuncLimitExprRule.arcsec⟩

instance funclimit_arccsc
  : AutoFuncLimit Arccsc x₀ (x₀ < -1 ∨ x₀ > 1) (Real.arccsc x₀)
:= ⟨FuncLimitExprRule.arccsc⟩

instance leftlimit_smul {k : ℝ} [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit ((k : ℝ') • f) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance leftlimit_add [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f + g) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance leftlimit_neg [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit (-f) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance leftlimit_sub [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f - g) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance leftlimit_mul [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f * g) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance leftlimit_inv [AutoLeftLimit f x₀ c₁ L₁]
  : AutoLeftLimit f⁻¹ x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance leftlimit_div [AutoLeftLimit f x₀ c₁ L₁] [AutoLeftLimit g x₀ c₂ L₂]
  : AutoLeftLimit (f / g) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
instance leftlimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoLeftLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoLeftLimit (f ∘ᵈ g) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= by
  constructor
  rintro ⟨h, h_dom, h_f, h_eq⟩
  rw [h_eq]
  exact LeftLimit.toExpr <| LeftLimit.CompSV f g
    (LeftLimit.fromExpr (AutoLeftLimit.eq (f := g) (x₀ := x₀) h))
    (by
      simpa only [RFunction.isContinuousAt, h_eq] using
        FuncLimit.fromExpr ((inst_f h).eq h_f))
-/

instance leftlimit_const {C : ℝ}
  : AutoLeftLimit (Const C) x₀ True C
:= ⟨fun _ => LeftLimitExprRule.const C⟩

instance leftlimit_ident
  : AutoLeftLimit Ident x₀ True x₀
:= ⟨fun _ => LeftLimitExprRule.ident⟩

instance leftlimit_abs
  : AutoLeftLimit Abs x₀ True |x₀|
:= ⟨fun _ => LeftLimitExprRule.abs⟩

instance leftlimit_sqrt
  : AutoLeftLimit Sqrt x₀ (x₀ > 0) √x₀
:= ⟨LeftLimitExprRule.sqrt⟩

instance leftlimit_power {a : ℝ}
  : AutoLeftLimit (Power a) x₀ (a > 0 ∧ x₀ > 0) (x₀ ^ a)
:= ⟨fun h => LeftLimitExprRule.power a h.1 h.2⟩

instance leftlimit_exp
  : AutoLeftLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => LeftLimitExprRule.exp⟩

instance leftlimit_expb {a : ℝ}
  : AutoLeftLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => LeftLimitExprRule.expb a h⟩

instance leftlimit_log
  : AutoLeftLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨LeftLimitExprRule.ln⟩

instance leftlimit_logb {a : ℝ}
  : AutoLeftLimit (Logb a) x₀ (a > 0 ∧ a ≠ 1 ∧ x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => LeftLimitExprRule.log
    (⟨a, And.intro h.1 h.2.1⟩ : {x : ℝ // x > 0 ∧ x ≠ 1}) h.2.2⟩

instance leftlimit_sin
  : AutoLeftLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => LeftLimitExprRule.sin⟩

instance leftlimit_cos
  : AutoLeftLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => LeftLimitExprRule.cos⟩

instance leftlimit_tan
  : AutoLeftLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨LeftLimitExprRule.tan⟩

instance leftlimit_cot
  : AutoLeftLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨LeftLimitExprRule.cot⟩

instance leftlimit_sec
  : AutoLeftLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨LeftLimitExprRule.sec⟩

instance leftlimit_csc
  : AutoLeftLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨LeftLimitExprRule.csc⟩

instance leftlimit_sinh
  : AutoLeftLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => LeftLimitExprRule.sinh⟩

instance leftlimit_cosh
  : AutoLeftLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => LeftLimitExprRule.cosh⟩

instance leftlimit_tanh
  : AutoLeftLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => LeftLimitExprRule.tanh⟩

instance leftlimit_coth
  : AutoLeftLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨LeftLimitExprRule.coth⟩

instance leftlimit_sech
  : AutoLeftLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => LeftLimitExprRule.sech⟩

instance leftlimit_csch
  : AutoLeftLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨LeftLimitExprRule.csch⟩

instance leftlimit_arcsin
  : AutoLeftLimit Arcsin x₀ (x₀ > -1 ∧ x₀ ≤ 1) (Real.arcsin x₀)
:= ⟨LeftLimitExprRule.arcsin⟩

instance leftlimit_arccos
  : AutoLeftLimit Arccos x₀ (x₀ > -1 ∧ x₀ ≤ 1) (Real.arccos x₀)
:= ⟨LeftLimitExprRule.arccos⟩

instance leftlimit_arctan
  : AutoLeftLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => LeftLimitExprRule.arctan⟩

instance leftlimit_arccot
  : AutoLeftLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => LeftLimitExprRule.arccot⟩

instance leftlimit_arcsec
  : AutoLeftLimit Arcsec x₀ (x₀ ≤ -1 ∨ x₀ > 1) (Real.arcsec x₀)
:= ⟨LeftLimitExprRule.arcsec⟩

instance leftlimit_arccsc
  : AutoLeftLimit Arccsc x₀ (x₀ ≤ -1 ∨ x₀ > 1) (Real.arccsc x₀)
:= ⟨LeftLimitExprRule.arccsc⟩

instance rightlimit_smul {k : ℝ} [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit ((k : ℝ') • f) x₀ c₁ (k * L₁)
:= deriving_from lim_smul

instance rightlimit_add [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f + g) x₀ (c₁ ∧ c₂) (L₁ + L₂)
:= sorry -- deriving_from lim_add

instance rightlimit_neg [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit (-f) x₀ c₁ (-L₁)
:= sorry -- deriving_from lim_neg

instance rightlimit_sub [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f - g) x₀ (c₁ ∧ c₂) (L₁ - L₂)
:= sorry -- deriving_from lim_sub

instance rightlimit_mul [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f * g) x₀ (c₁ ∧ c₂) (L₁ * L₂)
:= sorry -- deriving_from lim_mul

instance rightlimit_inv [AutoRightLimit f x₀ c₁ L₁]
  : AutoRightLimit f⁻¹ x₀ (c₁ ∧ L₁ ≠ 0) L₁⁻¹
:= deriving_from lim_inv

instance rightlimit_div [AutoRightLimit f x₀ c₁ L₁] [AutoRightLimit g x₀ c₂ L₂]
  : AutoRightLimit (f / g) x₀ (c₁ ∧ c₂ ∧ L₂ ≠ 0) (L₁ / L₂)
:= sorry -- deriving_from lim_div

/-
instance rightlimit_comp
    {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoRightLimit g x₀ c₁ L₁]
    [inst_f : ∀ h : c₁, AutoFuncLimit f (L₁ h) (c_f h) (L_f h)]
  : AutoRightLimit (f ∘ᵈ g) x₀
      (∃ h : c₁, ∃ h_dom : L₁ h ∈ Df, ∃ h_f : c_f h,
        L_f h h_f = f ⟨L₁ h, h_dom⟩)
      (fun h => L_f h.1 h.2.2.1)
:= by
  constructor
  rintro ⟨h, h_dom, h_f, h_eq⟩
  rw [h_eq]
  exact RightLimit.toExpr <| RightLimit.CompSV f g
    (RightLimit.fromExpr (AutoRightLimit.eq (f := g) (x₀ := x₀) h))
    (by
      simpa only [RFunction.isContinuousAt, h_eq] using
        FuncLimit.fromExpr ((inst_f h).eq h_f))
-/

instance rightlimit_const {C : ℝ}
  : AutoRightLimit (Const C) x₀ True C
:= ⟨fun _ => RightLimitExprRule.const C⟩

instance rightlimit_ident
  : AutoRightLimit Ident x₀ True x₀
:= ⟨fun _ => RightLimitExprRule.ident⟩

instance rightlimit_abs
  : AutoRightLimit Abs x₀ True |x₀|
:= ⟨fun _ => RightLimitExprRule.abs⟩

instance rightlimit_sqrt
  : AutoRightLimit Sqrt x₀ (x₀ ≥ 0) √x₀
:= ⟨RightLimitExprRule.sqrt⟩

instance rightlimit_power {a : ℝ}
  : AutoRightLimit (Power a) x₀ (a > 0 ∧ x₀ ≥ 0) (x₀ ^ a)
:= ⟨fun h => RightLimitExprRule.power a h.1 h.2⟩

instance rightlimit_exp
  : AutoRightLimit Exp x₀ True (exp1 ^ x₀)
:= ⟨fun _ => RightLimitExprRule.exp⟩

instance rightlimit_expb {a : ℝ}
  : AutoRightLimit (Expb a) x₀ (a > 0) (a ^ x₀)
:= ⟨fun h => RightLimitExprRule.expb a h⟩

instance rightlimit_log
  : AutoRightLimit Log x₀ (x₀ > 0) (Real.log x₀)
:= ⟨RightLimitExprRule.ln⟩

instance rightlimit_logb {a : {x : ℝ // x > 0 ∧ x ≠ 1}}
  : AutoRightLimit (Logb a) x₀ (x₀ > 0) (Real.logb a x₀)
:= ⟨fun h => RightLimitExprRule.logb a h⟩

instance rightlimit_sin
  : AutoRightLimit Sin x₀ True (Real.sin x₀)
:= ⟨fun _ => RightLimitExprRule.sin⟩

instance rightlimit_cos
  : AutoRightLimit Cos x₀ True (Real.cos x₀)
:= ⟨fun _ => RightLimitExprRule.cos⟩

instance rightlimit_tan
  : AutoRightLimit Tan x₀ (Real.cos x₀ ≠ 0) (Real.tan x₀)
:= ⟨RightLimitExprRule.tan⟩

instance rightlimit_cot
  : AutoRightLimit Cot x₀ (Real.sin x₀ ≠ 0) (Real.cot x₀)
:= ⟨RightLimitExprRule.cot⟩

instance rightlimit_sec
  : AutoRightLimit Sec x₀ (Real.cos x₀ ≠ 0) (Real.sec x₀)
:= ⟨RightLimitExprRule.sec⟩

instance rightlimit_csc
  : AutoRightLimit Csc x₀ (Real.sin x₀ ≠ 0) (Real.csc x₀)
:= ⟨RightLimitExprRule.csc⟩

instance rightlimit_sinh
  : AutoRightLimit Sinh x₀ True (Real.sinh x₀)
:= ⟨fun _ => RightLimitExprRule.sinh⟩

instance rightlimit_cosh
  : AutoRightLimit Cosh x₀ True (Real.cosh x₀)
:= ⟨fun _ => RightLimitExprRule.cosh⟩

instance rightlimit_tanh
  : AutoRightLimit Tanh x₀ True (Real.tanh x₀)
:= ⟨fun _ => RightLimitExprRule.tanh⟩

instance rightlimit_coth
  : AutoRightLimit Coth x₀ (x₀ ≠ 0) (Real.coth x₀)
:= ⟨RightLimitExprRule.coth⟩

instance rightlimit_sech
  : AutoRightLimit Sech x₀ True (Real.sech x₀)
:= ⟨fun _ => RightLimitExprRule.sech⟩

instance rightlimit_csch
  : AutoRightLimit Csch x₀ (x₀ ≠ 0) (Real.csch x₀)
:= ⟨RightLimitExprRule.csch⟩

instance rightlimit_arcsin
  : AutoRightLimit Arcsin x₀ (x₀ ≥ -1 ∧ x₀ < 1) (Real.arcsin x₀)
:= ⟨RightLimitExprRule.arcsin⟩

instance rightlimit_arccos
  : AutoRightLimit Arccos x₀ (x₀ ≥ -1 ∧ x₀ < 1) (Real.arccos x₀)
:= ⟨RightLimitExprRule.arccos⟩

instance rightlimit_arctan
  : AutoRightLimit Arctan x₀ True (Real.arctan x₀)
:= ⟨fun _ => RightLimitExprRule.arctan⟩

instance rightlimit_arccot
  : AutoRightLimit Arccot x₀ True (Real.arccot x₀)
:= ⟨fun _ => RightLimitExprRule.arccot⟩

instance rightlimit_arcsec
  : AutoRightLimit Arcsec x₀ (x₀ < -1 ∨ x₀ ≥ 1) (Real.arcsec x₀)
:= ⟨RightLimitExprRule.arcsec⟩

instance rightlimit_arccsc
  : AutoRightLimit Arccsc x₀ (x₀ < -1 ∨ x₀ ≥ 1) (Real.arccsc x₀)
:= ⟨RightLimitExprRule.arccsc⟩

end
