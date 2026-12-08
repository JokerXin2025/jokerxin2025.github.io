/-
    «Calculus_21».Integral.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs
import «Calculus_21».Limit.Continuity
import «Calculus_21».Integral.Interval
import «Calculus_21».Integral.Continuous
import «Calculus_21».Integral.NewtonLeibniz


/-! # Oriented Riemann integrals with interior tags

Domain coverage and all sampled values are restricted to the open interval.
The positive-orientation net is extended by sign reversal and the zero integral.
-/

def Ioo' (a b : ℝ) : Set ℝ := Ioo (min a b) (max a b)
def Icc' (a b : ℝ) : Set ℝ := Icc (min a b) (max a b)

def Integral (F : RFunction) (a b I : ℝ) : Prop :=
  if a < b then PositiveIntegral F a b I
  else if b < a then PositiveIntegral F b a (-I)
  else I = 0

def RFunction.isIntegrableOn (F : RFunction) (a b : ℝ) : Prop :=
  ∃ I, Integral F a b I

namespace Integral
variable {F G : RFunction} {a b c I₁ I₂ : ℝ}

theorem iff_of_lt (h_ab : a < b)
  : Integral F a b I₁ ↔ PositiveIntegral F a b I₁
:= by unfold Integral; grind

theorem iff_of_gt (h_ab : b < a)
  : Integral F a b I₁ ↔ PositiveIntegral F b a (-I₁)
:= by unfold Integral; grind

theorem iff_same
  : Integral F a a I₁ ↔ I₁ = 0
:= by unfold Integral; grind

theorem unique
  : Integral F a b I₁ → Integral F a b I₂ → I₁ = I₂
:= by
  intro h₁ h₂
  rcases lt_trichotomy a b with hab | hab | hba
  · exact ((iff_of_lt hab).mp h₁).unique ((iff_of_lt hab).mp h₂)
  · subst b
    exact (iff_same.mp h₁).trans (iff_same.mp h₂).symm
  · exact neg_injective (((iff_of_gt hba).mp h₁).unique ((iff_of_gt hba).mp h₂))

theorem domain (h : Integral F a b I₁) : Ioo' a b ⊆ F.domain
:= by
  rcases lt_trichotomy a b with hab | hab | hba
  · simpa only [Ioo', min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
      using ((iff_of_lt hab).mp h).domain
  · subst b
    simp [Ioo']
  · simpa only [Ioo', min_eq_right (le_of_lt hba), max_eq_left (le_of_lt hba)]
      using ((iff_of_gt hba).mp h).domain

/-- Only the map and domain on the open interval matter. -/
theorem congr (h : Integral F a b I₁)
    (hdom : Ioo' a b ⊆ G.domain)
    (heq : ∀ x ∈ Ioo' a b, F.map x = G.map x)
  : Integral G a b I₁
:= by
  rcases lt_trichotomy a b with hab | hab | hba
  · simp only [Ioo', min_eq_left (le_of_lt hab),
      max_eq_right (le_of_lt hab)] at hdom heq
    exact (iff_of_lt hab).mpr (((iff_of_lt hab).mp h).congr hdom heq)
  · subst b
    exact iff_same.mpr (iff_same.mp h)
  · simp only [Ioo', min_eq_right (le_of_lt hba),
      max_eq_left (le_of_lt hba)] at hdom heq
    exact (iff_of_gt hba).mpr (((iff_of_gt hba).mp h).congr hdom heq)

theorem same (F : RFunction) (a : ℝ)
  : Integral F a a 0
:= iff_same.mpr rfl

theorem reverse (h : Integral F a b I₁)
  : Integral F b a (-I₁)
:= by
  rcases lt_trichotomy a b with hab | hab | hba
  · apply (iff_of_gt hab).mpr
    simpa only [neg_neg] using (iff_of_lt hab).mp h
  · subst b
    exact iff_same.mpr (by rw [iff_same.mp h, neg_zero])
  · exact (iff_of_lt hba).mpr ((iff_of_gt hba).mp h)

theorem mono (hab : a ≤ b) (hF : Integral F a b I₁)
    (hG : Integral G a b I₂)
    (hle : ∀ x ∈ Ioo' a b, F.map x ≤ G.map x)
  : I₁ ≤ I₂
:= by
  rcases lt_or_eq_of_le hab with hab | hab
  · simp only [Ioo', min_eq_left (le_of_lt hab),
      max_eq_right (le_of_lt hab)] at hle
    exact ((iff_of_lt hab).mp hF).mono ((iff_of_lt hab).mp hG) hle
  · subst b
    rw [iff_same.mp hF, iff_same.mp hG]

theorem const (k a b : ℝ)
  : Integral (Const k) a b (k * (b - a))
:= by
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (iff_of_lt hab).mpr (PositiveIntegral.const k hab)
  · subst b
    simpa only [sub_self, mul_zero] using (same (Const k) a)
  · apply (iff_of_gt hba).mpr
    convert PositiveIntegral.const k hba using 1
    ring

theorem add
  : Integral F a b I₁ → Integral G a b I₂ → Integral (F + G) a b (I₁ + I₂)
:= by
  intro hF hG
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (iff_of_lt hab).mpr (((iff_of_lt hab).mp hF).add ((iff_of_lt hab).mp hG))
  · subst b
    exact iff_same.mpr (by rw [iff_same.mp hF, iff_same.mp hG, add_zero])
  · apply (iff_of_gt hba).mpr
    simpa only [neg_add] using (((iff_of_gt hba).mp hF).add ((iff_of_gt hba).mp hG))

theorem smul {k : ℝ}
  : Integral F a b I₁ → Integral (k • F) a b (k * I₁)
:= by
  intro h
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (iff_of_lt hab).mpr (((iff_of_lt hab).mp h).smul k)
  · subst b
    exact iff_same.mpr (by rw [iff_same.mp h, mul_zero])
  · apply (iff_of_gt hba).mpr
    simpa only [mul_neg] using (((iff_of_gt hba).mp h).smul k)

theorem neg
  : Integral F a b I₁ → Integral (-F) a b (-I₁)
:= sorry

theorem sub
  : Integral F a b I₁ → Integral G a b I₂ → Integral (F - G) a b (I₁ - I₂)
:= by
  intro hF hG
  have h := hF.add hG.neg
  exact h.congr h.domain (fun x _ => (sub_eq_add_neg (F.map x) (G.map x)).symm)

theorem nonneg
    (h_int : Integral F a b I₁)
    (h_fpos : ∀ x ∈ Ioo' a b, 0 ≤ F.map x)
  : 0 ≤ I₁
:= sorry

/-- Both pieces must be integrable; no ordering of the three endpoints is needed. -/
theorem split (hab : Integral F a b I₁) (hbc : Integral F b c I₂)
    (hdom : Ioo' a c ⊆ F.domain)
  : Integral F a c (I₁ + I₂)
:= by
  have forward : ∀ {l m r v w : ℝ}, l < m → m < r →
      Integral F l m v → Integral F m r w →
      Ioo' l r ⊆ F.domain → Integral F l r (v + w) := by
    intro l m r v w hlm hmr hl hr hd
    exact (iff_of_lt (lt_trans hlm hmr)).mpr
      (((iff_of_lt hlm).mp hl).append ((iff_of_lt hmr).mp hr)
        (by simpa [Ioo', min_eq_left (lt_trans hlm hmr).le,
          max_eq_right (lt_trans hlm hmr).le] using hd))
  by_cases heq : a = b
  · subst b
    rw [iff_same.mp hab, zero_add]
    exact hbc
  by_cases heq' : b = c
  · subst c
    rw [iff_same.mp hbc, add_zero]
    exact hab
  by_cases heq'' : a = c
  · subst c
    have hv := hab.unique hbc.reverse
    convert same F a using 1
    linarith
  rcases lt_or_gt_of_ne heq with h_ab | h_ba
  · rcases lt_or_gt_of_ne heq' with h_bc | h_cb
    · exact forward h_ab h_bc hab hbc hdom
    · rcases lt_or_gt_of_ne heq'' with h_ac | h_ca
      · have hp := (iff_of_lt h_ab).mp hab
        obtain ⟨u, hu⟩ := hp.left_integrable h_ac h_cb
        have hv := hp.split_value hu ((iff_of_gt h_cb).mp hbc)
        apply (iff_of_lt h_ac).mpr
        convert hu using 1
        linarith
      · have hp := (iff_of_gt h_cb).mp hbc
        obtain ⟨u, hu⟩ := hp.left_integrable h_ca h_ab
        have hv := hp.split_value hu ((iff_of_lt h_ab).mp hab)
        apply (iff_of_gt h_ca).mpr
        convert hu using 1
        linarith
  · rcases lt_or_gt_of_ne heq' with h_bc | h_cb
    · rcases lt_or_gt_of_ne heq'' with h_ac | h_ca
      · have hp := (iff_of_lt h_bc).mp hbc
        obtain ⟨u, hu⟩ := hp.right_integrable h_ba h_ac
        have hv := hp.split_value ((iff_of_gt h_ba).mp hab) hu
        apply (iff_of_lt h_ac).mpr
        convert hu using 1
        linarith
      · have hp := (iff_of_gt h_ba).mp hab
        obtain ⟨u, hu⟩ := hp.right_integrable h_bc h_ca
        have hv := hp.split_value ((iff_of_lt h_bc).mp hbc) hu
        apply (iff_of_gt h_ca).mpr
        convert hu using 1
        linarith
    · have hr := (forward h_cb h_ba hbc.reverse hab.reverse
        (by simpa only [Ioo', min_comm c a, max_comm c a] using hdom)).reverse
      convert hr using 1
      ring

/-- A conservative Newton-Leibniz law requiring two-sided derivatives even at
the endpoints, as well as integrability of the integrand. -/
theorem newtonLeibniz {F G : RFunction} {a b : ℝ}
    (hInt : F.isIntegrableOn a b)
    (hGdom : Icc' a b ⊆ G.domain)
    (hDeriv : ∀ x ∈ Icc' a b, Deriv G x (F.map x))
  : Integral F a b (G.map b - G.map a)
:= by
  obtain ⟨v, hv⟩ := hInt
  rcases lt_trichotomy a b with hab | hab | hba
  · have hp := (iff_of_lt hab).mp hv
    simp only [Icc', min_eq_left (le_of_lt hab),
      max_eq_right (le_of_lt hab)] at hGdom hDeriv
    exact (iff_of_lt hab).mpr ((hp.newtonLeibniz hGdom hDeriv) ▸ hp)
  · subst b
    simpa only [sub_self] using same F a
  · have hp := (iff_of_gt hba).mp hv
    simp only [Icc', min_eq_right (le_of_lt hba),
      max_eq_left (le_of_lt hba)] at hGdom hDeriv
    apply (iff_of_gt hba).mpr
    have heq := hp.newtonLeibniz hGdom hDeriv
    convert heq ▸ hp using 1
    ring

theorem changeDomain (h : Integral F a b I₁) {dom : Set ℝ}
    (hdom : Ioo' a b ⊆ dom) : Integral ⟨F.map, dom⟩ a b I₁ :=
  h.congr hdom (fun _ _ => rfl)

theorem total (h : Integral F a b I₁) :
    Integral (total F.map) a b I₁ :=
  h.congr (fun _ _ => trivial) (fun _ _ => rfl)

theorem bounded (h : Integral F a b I₁)
  : ∃ M > 0, ∀ x ∈ Ioo' a b, |F.map x| < M
:= by
  rcases lt_trichotomy a b with hab | hab | hba
  · simpa only [Ioo', min_eq_left hab.le, max_eq_right hab.le]
      using ((iff_of_lt hab).mp h).bounded
  · subst b
    exact ⟨1, zero_lt_one, by simp [Ioo']⟩
  · simpa only [Ioo', min_eq_right hba.le, max_eq_left hba.le]
      using ((iff_of_gt hba).mp h).bounded

theorem split_ordered (hab : Integral F a b I₁) (hbc : Integral F b c I₂)
    (h_ab : a < b) (h_bc : b < c) (hb : b ∈ F.domain)
  : Integral F a c (I₁ + I₂)
:= by
  apply hab.split hbc
  intro x hx
  simp only [Ioo', min_eq_left (lt_trans h_ab h_bc).le,
    max_eq_right (lt_trans h_ab h_bc).le] at hx
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · apply hab.domain
    simpa only [Ioo', min_eq_left h_ab.le, max_eq_right h_ab.le]
      using (show x ∈ Ioo a b from ⟨hx.1, hxb⟩)
  · exact hxb ▸ hb
  · apply hbc.domain
    simpa only [Ioo', min_eq_left h_bc.le, max_eq_right h_bc.le]
      using (show x ∈ Ioo b c from ⟨hbx, hx.2⟩)

end Integral

namespace RFunction.isIntegrableOn
variable {F G : RFunction} {a b c d : ℝ}

theorem domain (h : F.isIntegrableOn a b) : Ioo' a b ⊆ F.domain := by
  obtain ⟨I₁, h⟩ := h
  exact h.domain

theorem congr (h : F.isIntegrableOn a b)
    (hdom : Ioo' a b ⊆ G.domain)
    (heq : ∀ x ∈ Ioo' a b, F.map x = G.map x)
  : G.isIntegrableOn a b
:= by
  obtain ⟨I₁, h⟩ := h
  exact ⟨I₁, (h.congr hdom heq)⟩

theorem reverse
  : F.isIntegrableOn a b → F.isIntegrableOn b a
:= fun ⟨I₁, h_F⟩ => ⟨-I₁, h_F.reverse⟩

theorem smul {k : ℝ}
  : F.isIntegrableOn a b → (k • F).isIntegrableOn a b
:= fun ⟨I₁, h_F⟩ => ⟨k * I₁, h_F.smul⟩

theorem add
  : F.isIntegrableOn a b → G.isIntegrableOn a b → (F + G).isIntegrableOn a b
:= fun ⟨I₁, h_F⟩ ⟨I₂, h_G⟩ => ⟨I₁ + I₂, h_F.add h_G⟩

theorem neg
  : F.isIntegrableOn a b → (-F).isIntegrableOn a b
:= fun ⟨I₁, h_F⟩ => ⟨-I₁, h_F.neg⟩

theorem sub
  : F.isIntegrableOn a b → G.isIntegrableOn a b → (F - G).isIntegrableOn a b
:= fun ⟨I₁, h_F⟩ ⟨I₂, h_G⟩ => ⟨I₁ - I₂, h_F.sub h_G⟩

/-- Integrability restricts to any closed subinterval, in either orientation. -/
theorem subinterval (h : F.isIntegrableOn a b)
    (hsub : Icc' c d ⊆ Icc' a b) : F.isIntegrableOn c d
:= by
  have restrict_positive : ∀ {l r : ℝ}, l < r →
      Icc' l r ⊆ Icc' a b →
      ∃ w, PositiveIntegral F l r w := by
    intro l r hlr hsub'
    have hl := hsub' (show l ∈ Icc' l r from
      ⟨min_le_left _ _, le_max_left _ _⟩)
    have hr := hsub' (show r ∈ Icc' l r from
      ⟨min_le_right _ _, le_max_right _ _⟩)
    obtain ⟨v, hv⟩ := h
    rcases lt_trichotomy a b with hab | hab | hba
    · simp only [Icc', min_eq_left (le_of_lt hab),
        max_eq_right (le_of_lt hab)] at hl hr
      exact ((Integral.iff_of_lt hab).mp hv).subinterval hl.1 hlr hr.2
    · subst b
      simp only [Icc', min_self, max_self, mem_Icc] at hl hr
      exfalso
      linarith [hl.1, hr.2]
    · simp only [Icc', min_eq_right (le_of_lt hba),
        max_eq_left (le_of_lt hba)] at hl hr
      exact ((Integral.iff_of_gt hba).mp hv).subinterval hl.1 hlr hr.2
  rcases lt_trichotomy c d with hcd | hcd | hdc
  · obtain ⟨w, hw⟩ := restrict_positive hcd hsub
    exact ⟨w, (Integral.iff_of_lt hcd).mpr hw⟩
  · subst d
    exact ⟨0, Integral.same F c⟩
  · have hsub' : Icc' d c ⊆ Icc' a b := by
      simpa only [Icc', min_comm d c, max_comm d c] using hsub
    obtain ⟨w, hw⟩ := restrict_positive hdc hsub'
    refine ⟨-w, (Integral.iff_of_gt hdc).mpr ?_⟩
    simpa only [neg_neg] using hw

/-- The existing one-sided endpoint continuity notion requires a strict interval. -/
theorem of_continuousInIcc (hab : a < b) (h : F.isContinuousInIcc a b) :
    F.isIntegrableOn a b
:= by
  obtain ⟨v, hv⟩ := PositiveIntegral.of_continuousInIcc hab h
  exact ⟨v, (Integral.iff_of_lt hab).mpr hv⟩

theorem of_continuous (h : F.isContinuousIn (Icc' a b)) :
    F.isIntegrableOn a b
:= by
  have ordered : ∀ {l r : ℝ}, l < r → F.isContinuousIn (Icc l r) →
      F.isIntegrableOn l r := by
    intro l r hlr hc
    apply of_continuousInIcc hlr
    refine ⟨fun x hx => hc x ⟨le_of_lt hx.1, le_of_lt hx.2⟩, ?_, ?_⟩
    · have hl := hc l ⟨le_refl _, le_of_lt hlr⟩
      refine ⟨hl.1, ?_, ?_⟩
      · obtain ⟨δ, hδ, hdom⟩ := hl.2.1
        exact ⟨δ, hδ, fun x hx => hdom ⟨by linarith [hx.1], hx.2, ne_of_gt hx.1⟩⟩
      · intro ε hε
        obtain ⟨δ, hδ, hnear⟩ := hl.2.2 ε hε
        exact ⟨δ, hδ, fun x hx => hnear x ⟨by linarith [hx.1], hx.2, ne_of_gt hx.1⟩⟩
    · have hr := hc r ⟨le_of_lt hlr, le_refl _⟩
      refine ⟨hr.1, ?_, ?_⟩
      · obtain ⟨δ, hδ, hdom⟩ := hr.2.1
        exact ⟨δ, hδ, fun x hx => hdom ⟨hx.1, by linarith [hx.2], ne_of_lt hx.2⟩⟩
      · intro ε hε
        obtain ⟨δ, hδ, hnear⟩ := hr.2.2 ε hε
        exact ⟨δ, hδ, fun x hx => hnear x ⟨hx.1, by linarith [hx.2], ne_of_lt hx.2⟩⟩
  rcases lt_trichotomy a b with hab | hab | hba
  · apply ordered hab
    simpa only [Icc', min_eq_left (le_of_lt hab),
      max_eq_right (le_of_lt hab)] using h
  · subst b
    exact ⟨0, Integral.same F a⟩
  · apply RFunction.isIntegrableOn.reverse
    apply ordered hba
    simpa only [Icc', min_eq_right (le_of_lt hba),
      max_eq_left (le_of_lt hba)] using h

end RFunction.isIntegrableOn
