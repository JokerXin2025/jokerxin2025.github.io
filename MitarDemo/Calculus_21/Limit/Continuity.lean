/-
    «Calculus_21».Limit.Continuity
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Tactics.Rules


/-! # Definitions of Function's Continuity -/

namespace Calculus_21.RFunction
variable (f : RFunction)

/-- Continuous at Some Point -/
def isContinuousAt (x₀ : ℝ) : Prop :=
  (f x₀).isDefined ∧ lim x₀ f = ↑(f x₀)

/-- Continuous Everywhere -/
def isContinuous : Prop :=
  ∀ x ∈ f.domain, f.isContinuousAt x

/-- Continuous on the set `A` -/
def isContinuousOn (A : Set ℝ) : Prop :=
  ∀ x ∈ f.domain ∩ A, f.isContinuousAt x

/-- Left Continuous at Some Point -/
def isLeftContinuousAt (x₀ : ℝ) : Prop :=
  lim₋ x₀ f = ↑(f x₀)

/-- Right Continuous at Some Point -/
def isRightContinuousAt (x₀ : ℝ) : Prop :=
  lim₊ x₀ f = ↑(f x₀)

/-- The real-valued function `f` is continuous on the closed interval `Icc l r`,
where continuity at the endpoints actually represents right continuity and left continuity
respectively. -/
def isContinuousInIcc (l r : ℝ) : Prop :=
  f.isContinuousOn (Ioo l r) ∧ f.isRightContinuousAt l ∧ f.isLeftContinuousAt r


/-! # Core Properties of Function's Continuity -/

/-
/-- RFunction Limit Composition (Special Version)
    - This version requires outer function `f` to be continuous at `u₀` -/
theorem FuncLimit.CompSV {x₀ : ℝ} {u₀ : Df} (f g : RFunction)
    (h_u₀ : FuncLimit g x₀ u₀)
    (h_F_cont : f.isContinuousAt u₀)
  : FuncLimit (f ∘ᵈ g) x₀ (f u₀)
:= sorry

/-- Left limit composition with a continuous outer function. -/
theorem LeftLimit.CompSV {x₀ : ℝ} {u₀ : Df}
    (f : RFunction Df) (g : RFunction Dg)
    (h_g : LeftLimit g x₀ u₀) (h_f : f.isContinuousAt u₀)
  : LeftLimit (f ∘ᵈ g) x₀ (f u₀)
:= by
  obtain ⟨η, hη, h_f_dom⟩ := h_f.1
  have h_f_dom' : Nbho (u₀ : ℝ) η ⊆ Df := by
    intro u hu
    by_cases h : u = (u₀ : ℝ)
    · simpa only [h] using u₀.property
    · exact h_f_dom ⟨hu.1, hu.2, h⟩
  constructor
  · obtain ⟨δ₁, hδ₁, h_g_dom⟩ := h_g.1
    obtain ⟨δ₂, hδ₂, h_g_near⟩ := h_g.2 η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hx
    have hx₁ : x ∈ Ioo (x₀ - δ₁) x₀ :=
      ⟨by linarith [hx.1, min_le_left δ₁ δ₂], hx.2⟩
    have hx₂ : x ∈ Ioo (x₀ - δ₂) x₀ :=
      ⟨by linarith [hx.1, min_le_right δ₁ δ₂], hx.2⟩
    exact ⟨h_g_dom hx₁, h_f_dom' (h_g_near ⟨x, h_g_dom hx₁⟩ hx₂)⟩
  · intro ε hε
    obtain ⟨δ_f, hδ_f, h_f_near⟩ := h_f.2 ε hε
    obtain ⟨δ_g, hδ_g, h_g_near⟩ := h_g.2 δ_f hδ_f
    refine ⟨δ_g, hδ_g, ?_⟩
    intro x hx
    let u : Df := ⟨g ⟨x, x.property.1⟩, x.property.2⟩
    have hu : (u : ℝ) ∈ Nbho (u₀ : ℝ) δ_f :=
      h_g_near ⟨x, x.property.1⟩ hx
    change f u ∈ Nbho (f u₀) ε
    by_cases h : (u : ℝ) = (u₀ : ℝ)
    · rw [Subtype.ext h]
      exact ⟨by linarith, by linarith⟩
    · exact h_f_near u ⟨hu.1, hu.2, h⟩

/-- Right limit composition with a continuous outer function. -/
theorem RightLimit.CompSV {x₀ : ℝ} {Df Dg : RSet} {u₀ : Df}
    (f : RFunction Df) (g : RFunction Dg)
    (h_g : RightLimit g x₀ u₀) (h_f : f.isContinuousAt u₀)
  : RightLimit (f ∘ᵈ g) x₀ (f u₀)
:= by
  obtain ⟨η, hη, h_f_dom⟩ := h_f.1
  have h_f_dom' : Nbho (u₀ : ℝ) η ⊆ Df := by
    intro u hu
    by_cases h : u = (u₀ : ℝ)
    · simpa only [h] using u₀.property
    · exact h_f_dom ⟨hu.1, hu.2, h⟩
  constructor
  · obtain ⟨δ₁, hδ₁, h_g_dom⟩ := h_g.1
    obtain ⟨δ₂, hδ₂, h_g_near⟩ := h_g.2 η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hx
    have hx₁ : x ∈ Ioo x₀ (x₀ + δ₁) :=
      ⟨hx.1, by linarith [hx.2, min_le_left δ₁ δ₂]⟩
    have hx₂ : x ∈ Ioo x₀ (x₀ + δ₂) :=
      ⟨hx.1, by linarith [hx.2, min_le_right δ₁ δ₂]⟩
    exact ⟨h_g_dom hx₁, h_f_dom' (h_g_near ⟨x, h_g_dom hx₁⟩ hx₂)⟩
  · intro ε hε
    obtain ⟨δ_f, hδ_f, h_f_near⟩ := h_f.2 ε hε
    obtain ⟨δ_g, hδ_g, h_g_near⟩ := h_g.2 δ_f hδ_f
    refine ⟨δ_g, hδ_g, ?_⟩
    intro x hx
    let u : Df := ⟨g ⟨x, x.property.1⟩, x.property.2⟩
    have hu : (u : ℝ) ∈ Nbho (u₀ : ℝ) δ_f :=
      h_g_near ⟨x, x.property.1⟩ hx
    change f u ∈ Nbho (f u₀) ε
    by_cases h : (u : ℝ) = (u₀ : ℝ)
    · rw [Subtype.ext h]
      exact ⟨by linarith, by linarith⟩
    · exact h_f_near u ⟨hu.1, hu.2, h⟩
-/

namespace Continuity
variable (f g : RFunction) (k x₀ : ℝ) (n : ℕ)

/-
/-- Enlarging the domain to `Iii` preserves continuity of the same map. -/
lemma total (h : f.isContinuousAt x₀)
    : (RFunction.total f).isContinuousAt x₀
:= by
  script_infer
    f.isContinuousAt x₀ => FuncLimit f x₀ (f x₀)
                          := h.2
                       => FuncLimit (RFunction.total f) x₀ (f x₀)
                          := FuncLimit.Congr ?_
                            ⟨1, zero_lt_one, subset_univ _, fun _ _ => rfl⟩
                       => (RFunction.total f).isContinuousAt x₀
                          := ⟨trivial, ?_⟩
-/

/-
theorem Congr
    (h_F : f.isContinuousAt x₀)
    (h_congr : ∃ δ > 0, Nbho x₀ δ ⊆ g.domain ∧
      ∀ x ∈ Nbho x₀ δ, f x = g x)
  : g.isContinuousAt x₀
:= by
  rcases h_congr with ⟨δ, hδ, hG_dom, heq⟩
  have h_x₀ : x₀ ∈ Nbho x₀ δ := ⟨by linarith, by linarith⟩
  refine ⟨hG_dom h_x₀, ?_⟩
  rw [← heq x₀ h_x₀]
  apply FuncLimit.Congr h_F.2
  refine ⟨δ, hδ, ?_, ?_⟩
  · intro _ h_x
    exact hG_dom (Nbhd_subset_Nbho h_x)
  · intro _ h_x
    exact heq _ (Nbhd_subset_Nbho h_x)
-/

theorem neg
  : f.isContinuousAt x₀ → (-f).isContinuousAt x₀
:= by
  intro ⟨h_def, h_cont⟩
  script_split_and
  · sorry -- exact h_def
  · change lim x₀ (-f) = ↑(- f x₀)
    have : (↑(- f x₀) : LimitValue).isProper := sorry
    change_to =.
    calc
      lim x₀ (-f)  =. - lim x₀ f
                      := by lim_neg
      _            =  ↑(- f x₀)
                      := by rw [h_cont]; sorry

theorem smul
  : f.isContinuousAt x₀ → ((k : ℝ') • f).isContinuousAt x₀
:= sorry

theorem add
  : f.isContinuousAt x₀ → g.isContinuousAt x₀ → (f + g).isContinuousAt x₀
:= sorry

theorem sub
  : f.isContinuousAt x₀ → g.isContinuousAt x₀ → (f - g).isContinuousAt x₀
:= sorry

theorem_info sub {
  -- name := "Continuity of differences"
}

theorem mul
  : f.isContinuousAt x₀ → g.isContinuousAt x₀ → (f * g).isContinuousAt x₀
:= sorry

theorem div
  : f.isContinuousAt x₀ → g.isContinuousAt x₀ → (f / g).isContinuousAt x₀
:= sorry

theorem inv
  : f.isContinuousAt x₀ → (f⁻¹).isContinuousAt x₀
:= sorry

theorem npow
  : f.isContinuousAt x₀ → (f ^ ((n : ℝ) : ℝ')).isContinuousAt x₀
:= sorry

/-
theorem comp
  : g.isContinuousAt x₀ → f.isContinuousAt (g x₀) → (f ∘ g).isContinuousAt x₀
:= (FuncLimit.CompSV f g · ·)
-/

end Continuity


/-! # Lemmas on Function's Continuity -/

/-
variable {f : RFunction} {l r C : ℝ}

/-- Minimum Values Theorem -/
theorem Min_Existence
    (h_l_lt_r : l < r)
    (h_cont : f.isContinuousInIcc l r)
  : ∃ m ∈ Icc l r, f.isMinimumPointOn (Icc l r) m
:= sorry

/-- Maximum Values Theorem -/
theorem Max_Existence
    (h_l_lt_r : l < r)
    (h_cont : f.isContinuousInIcc l r)
  : ∃ m ∈ Icc l r, f.isMaximumPointOn (Icc l r) m
:= sorry

/-- Intermediate Value Theorem -/
theorem Interm_Existence
    (h_l_lt_r : l < r)
    (_h_l_in_dom : l ∈ f.domain)
    (_h_r_in_dom : r ∈ f.domain)
    (h_interm : f l < C ∧ C < f r
                ∨ f r < C ∧ C < f l)
    (h_cont : f.isContinuousInIcc l r)
  : ∃ c ∈ Ioo l r, f c = C
:= sorry
-/

end Calculus_21.RFunction
