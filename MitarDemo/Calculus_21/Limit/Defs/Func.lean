/-
    «Calculus_21».Limit.Defs.Func
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude
import «Calculus_21».RFunction.Concepts


namespace Calculus_21

#page title "Function Limits"

#page sub title (label := "FunctionLimits.Neighborhood")
"Neighborhood"

/-- The open neighborhood of `x₀` with radius `δ`. -/
@[reducible]
def Nbho (x₀ δ : ℝ) : Set ℝ := {x | x₀ - δ < x ∧ x < x₀ + δ}

/-- The deleted neighborhood of `x₀` with radius `δ`. -/
@[reducible]
def Nbhd (x₀ δ : ℝ) : Set ℝ := {x | (x₀ - δ) < x ∧ x < (x₀ + δ) ∧ x ≠ x₀}

#page lemma mem_Nbho
  : x ∈ Nbho x₀ δ ↔ x₀ - δ < x ∧ x < x₀ + δ
:= by grind

#page lemma mem_Nbhd
  : x ∈ Nbhd x₀ δ ↔ x₀ - δ < x ∧ x < x₀ + δ ∧ x ≠ x₀
:= by grind

#page lemma Nbhd_subset_Nbho
  : Nbhd x₀ δ ⊆ Nbho x₀ δ
:= by grind

#page lemma Nbho_abs
  : ∀ x, x ∈ Nbho x₀ δ ↔ |x - x₀| < δ
:= by grind

/-
theorem_info Nbho_abs {
  name := "Neighborhood's Equivalent Statement by Absolute Value"
}
-/


#page sub title (label := "FunctionLimits.Definitions")
"Definitions"

section
variable (f : RFunction) (x₀ L : ℝ)

/-- The limit of real-valued function `f` at `x₀` is `L`. -/
def FuncLimit : Prop :=
  (∃ δ > 0, Nbhd x₀ δ ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Nbhd x₀ δ, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info FuncLimit {
  templates := [{
    label := "converge", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处收敛于" arg(2) }
  }]
}

/-- The left limit of real-valued function `f` at `x₀` is `L`. -/
def LeftLimit : Prop :=
  (∃ δ > 0, Ioo (x₀ - δ) x₀ ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo (x₀ - δ) x₀, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info LeftLimit {
  templates := [{
    label := "limit", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处的左极限为" arg(2) }
  }]
}

/-- The right limit of real-valued function `f` at `x₀` is `L`. -/
def RightLimit : Prop :=
  (∃ δ > 0, Ioo x₀ (x₀ + δ) ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo x₀ (x₀ + δ), ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info RightLimit {
  templates := [{
    label := "limit", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处的右极限为" arg(2) }
  }]
}

/-- The limit of real-valued function `f` at positive infinity is `L`. -/
def PosInftyLimit : Prop :=
  (∃ M > 0, Ioi M ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      ∀ x ∈ Ioi M, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info PosInftyLimit {
  templates := [{
    label := "limit", lang := zh, content :=
    template% { "函数" arg(0) "在正无穷处的极限为" arg(1) }
  }]
}

/-- The limit of real-valued function `f` at negative infinity is `L`. -/
def NegInftyLimit : Prop :=
  (∃ M > 0, Iio (-M) ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      ∀ x ∈ Iio (-M), ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info NegInftyLimit {
  templates := [{
    label := "limit", lang := zh, content :=
    template% { "函数" arg(0) "在负无穷处的极限为" arg(1) }
  }]
}

/-- The limit of real-valued function `f` at infinity is `L`. -/
def InftyLimit : Prop :=
  (∃ M > 0, Iio (-M) ∪ Ioi M ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      (∀ x ∈ Iio (-M), ↑(L - ε) < f x ∧ f x < ↑(L + ε))
      ∧ (∀ x ∈ Ioi M, ↑(L - ε) < f x ∧ f x < ↑(L + ε)))

decl_info InftyLimit {
  templates := [{
    label := "limit", lang := zh, content :=
    template% { "函数" arg(0) "在无穷远处的极限为" arg(1) }
  }]
}

end

namespace RFunction
variable (f : RFunction) (x₀ : ℝ)

/-- Real-valued function `f` converges at `x₀`. -/
def convergesAt : Prop :=
  ∃ L : ℝ, FuncLimit f x₀ L

decl_info convergesAt {
  templates := [{
    label := "converge", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处收敛" }
  }]
}

/-- Real-valued function `f` diverges at `x₀`. -/
def divergesAt : Prop :=
  ¬ f.convergesAt x₀

decl_info divergesAt {
  templates := [{
    label := "diverge", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处发散" }
  }]
}

def leftConvergesAt : Prop :=
  ∃ L : ℝ, LeftLimit f x₀ L

def leftDivergesAt : Prop :=
  ¬ f.leftConvergesAt x₀

def rightConvergesAt : Prop :=
  ∃ L : ℝ, RightLimit f x₀ L

def rightDivergesAt : Prop :=
  ¬ f.rightConvergesAt x₀

def convergesAtPosInfty : Prop :=
  ∃ L : ℝ, PosInftyLimit f L

def divergesAtPosInfty : Prop :=
  ¬ f.convergesAtPosInfty

def convergesAtNegInfty : Prop :=
  ∃ L : ℝ, NegInftyLimit f L

def divergesAtNegInfty : Prop :=
  ¬ f.convergesAtNegInfty

def convergesAtInfty : Prop :=
  ∃ L : ℝ, InftyLimit f L

def divergesAtInfty : Prop :=
  ¬ f.convergesAtInfty

end RFunction


#page sub title (label := "FunctionLimits.BasicProperties")
"Basic Properties"

section
variable {x₀ L₁ L₂ : ℝ} (f : RFunction) (g : RFunction)

#page lemma LimitUniqueLemma
    (h : ∀ ε > 0, ∃ x : ℝ, x ∈ Nbho L₁ ε ∧ x ∈ Nbho L₂ ε)
  : L₁ = L₂
:= by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases h ((L₂ - L₁) / 3) (by linarith) with ⟨_, h1, h2⟩
    rcases h1 with ⟨h1l, h1r⟩
    rcases h2 with ⟨h2l, h2r⟩
    linarith
  · rcases h ((L₁ - L₂) / 3) (by linarith) with ⟨_, h1, h2⟩
    rcases h1 with ⟨h1l, h1r⟩
    rcases h2 with ⟨h2l, h2r⟩
    linarith

/-- Uniqueness of RFunction Limit -/
theorem FuncLimit.unique
    (h₁ : FuncLimit f x₀ L₁) (h₂ : FuncLimit f x₀ L₂)
  : L₁ = L₂
:= by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨δ₁, hδ₁, h₁⟩
  rcases h₂.2 ε h_ε with ⟨δ₂, hδ₂, h₂⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have h_x₁ : x₀ + δ / 2 ∈ Nbhd x₀ δ₁ := by
    dsimp [Nbhd]
    exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [hδ₁, min_le_left δ₁ δ₂],
      by linarith [hδ]⟩
  have h_x₂ : x₀ + δ / 2 ∈ Nbhd x₀ δ₂ := by
    dsimp [Nbhd]
    exact ⟨by linarith [min_le_right δ₁ δ₂], by linarith [hδ₂, min_le_right δ₁ δ₂],
      by linarith [hδ]⟩
  sorry
  -- exact ⟨f (x₀ + δ / 2), h₁ _ h_x₁, h₂ _ h_x₂⟩

/-- A positive limit makes the function positive in a punctured neighborhood. -/
theorem FuncLimit.eventuallyPos
    (h_lim : FuncLimit f x₀ L₁) (h_L₁ : 0 < L₁)
  : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x > 0
:= sorry

/-- A negative limit makes the function negative in a punctured neighborhood. -/
theorem FuncLimit.eventuallyNeg
    (h_lim : FuncLimit f x₀ L₁) (h_L₁ : L₁ < 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Nbhd x₀ δ → f x < 0
:= sorry

/-- Local Boundedness of Convergent RFunction -/
theorem FuncLimit_Bounded
    (h_conv : f.convergesAt x₀)
  : f.isLocallyBounded x₀
:= sorry

/-- Uniqueness of Left Limit -/
theorem LeftLimit.unique
    (h₁ : LeftLimit f x₀ L₁) (h₂ : LeftLimit f x₀ L₂)
  : L₁ = L₂
:= by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨δ₁, hδ₁, h₁⟩
  rcases h₂.2 ε h_ε with ⟨δ₂, hδ₂, h₂⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have h_x₁ : x₀ - δ / 2 ∈ Ioo (x₀ - δ₁) x₀ := by
    exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [hδ]⟩
  have h_x₂ : x₀ - δ / 2 ∈ Ioo (x₀ - δ₂) x₀ := by
    exact ⟨by linarith [min_le_right δ₁ δ₂], by linarith [hδ]⟩
  sorry
  -- exact ⟨f (x₀ - δ / 2), h₁ _ h_x₁, h₂ _ h_x₂⟩

/-- Uniqueness of Right Limit -/
theorem RightLimit.unique
    (h₁ : RightLimit f x₀ L₁) (h₂ : RightLimit f x₀ L₂)
  : L₁ = L₂
:= by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨δ₁, hδ₁, h₁⟩
  rcases h₂.2 ε h_ε with ⟨δ₂, hδ₂, h₂⟩
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have h_x₁ : x₀ + δ / 2 ∈ Ioo x₀ (x₀ + δ₁) := by
    exact ⟨by linarith [hδ], by linarith [hδ₁, min_le_left δ₁ δ₂]⟩
  have h_x₂ : x₀ + δ / 2 ∈ Ioo x₀ (x₀ + δ₂) := by
    exact ⟨by linarith [hδ], by linarith [hδ₂, min_le_right δ₁ δ₂]⟩
  sorry
  -- exact ⟨F.map (x₀ + δ / 2), h₁ _ h_x₁, h₂ _ h_x₂⟩

/-- Uniqueness of Limit at Positive Infinity -/
theorem PosInftyLimit.unique
    (h₁ : PosInftyLimit f L₁) (h₂ : PosInftyLimit f L₂)
  : L₁ = L₂
:= by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨M₁, hM₁, h₁⟩
  rcases h₂.2 ε h_ε with ⟨M₂, hM₂, h₂⟩
  sorry
  -- exact ⟨f (max M₁ M₂ + 1), h₁ _ (by change M₁ < max M₁ M₂ + 1; linarith [le_max_left M₁ M₂]), h₂ _ (by change M₂ < max M₁ M₂ + 1; linarith [le_max_right M₁ M₂])⟩

/-- Local Boundedness of RFunction Convergent at Positive Infinity -/
theorem PosInftyLimit_Bounded
    (h_conv : f.convergesAtPosInfty)
  : f.isLocallyBoundedAtPosInfty
:= sorry /-by
  rcases h_conv with ⟨L₁, hL⟩
  rcases hL with ⟨hdom, hlim⟩
  rcases hlim 1 (by norm_num) with ⟨M, hM, hmap⟩
  refine ⟨M + 1, by linarith, |L₁| + 2, by positivity, ?_⟩
  intro x h_x
  have h_xM : x ∈ Ioi M := by
    change M < x
    rcases h_x with ⟨_, h_xle⟩
    change M + 1 ≤ x at h_xle
    linarith
  have hv := hmap x h_xM
  rw [Nbho_abs] at hv
  have htri : |F.map x| ≤ |F.map x - L₁| + |L₁| := by
    calc
      |F.map x| = |(F.map x - L₁) + L₁| := by ring_nf
      _ ≤ |F.map x - L₁| + |L₁| := abs_add_le _ _
  linarith-/

/-- Uniqueness of Limit at Negative Infinity -/
theorem NegInftyLimit.unique
    (h₁ : NegInftyLimit f L₁) (h₂ : NegInftyLimit f L₂)
  : L₁ = L₂
:= sorry /-by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨M₁, hM₁, h₁⟩
  rcases h₂.2 ε h_ε with ⟨M₂, hM₂, h₂⟩
  exists f (-(max M₁ M₂ + 1))
  constructor
  · exact h₁ _ (by change -(max M₁ M₂ + 1) < -M₁; linarith [le_max_left M₁ M₂])
  · exact h₂ _ (by change -(max M₁ M₂ + 1) < -M₂; linarith [le_max_right M₁ M₂])-/

/-- Local Boundedness of RFunction Convergent at Negative Infinity -/
theorem NegInftyLimit_Bounded
    (h_conv : f.convergesAtNegInfty)
  : f.isLocallyBoundedAtNegInfty
:= sorry /-by
  rcases h_conv with ⟨L₁, hL⟩
  rcases hL with ⟨hdom, hlim⟩
  rcases hlim 1 (by norm_num) with ⟨M, hM, hmap⟩
  refine ⟨M + 1, by linarith, |L₁| + 2, by positivity, ?_⟩
  intro x h_x
  have h_xM : x ∈ Iio (-M) := by
    change x < -M
    rcases h_x with ⟨_, h_xle⟩
    change x ≤ -(M + 1) at h_xle
    linarith
  have hv := hmap x h_xM
  rw [Nbho_abs] at hv
  have htri : |F.map x| ≤ |F.map x - L₁| + |L₁| := by
    calc
      |F.map x| = |(F.map x - L₁) + L₁| := by ring_nf
      _ ≤ |F.map x - L₁| + |L₁| := abs_add_le _ _
  linarith-/

/-- Uniqueness of Limit at Infinity -/
theorem InftyLimit.unique
    (h₁ : InftyLimit f L₁) (h₂ : InftyLimit f L₂)
  : L₁ = L₂
:= sorry /-by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨M₁, hM₁, h₁neg, h₁pos⟩
  rcases h₂.2 ε h_ε with ⟨M₂, hM₂, h₂neg, h₂pos⟩
  refine ⟨F.map (max M₁ M₂ + 1), ?_, ?_⟩
  · apply h₁pos
    change M₁ < max M₁ M₂ + 1
    linarith [le_max_left M₁ M₂]
  · apply h₂pos
    change M₂ < max M₁ M₂ + 1
    linarith [le_max_right M₁ M₂]-/

/-
/-- A function converging to a nonzero value is locally nonzero. -/
theorem FuncLimit.LocallyNeZero
    (h_lim : FuncLimit f x₀ L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Nbhd x₀ δ → f x ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun x hx hzero => ?_⟩
  have hnear := hmap x hx
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- A function with a nonzero left limit is locally nonzero from the left. -/
theorem LeftLimit.LocallyNeZero
    (h_lim : LeftLimit f x₀ L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Ioo (x₀ - δ) x₀ → f x ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun x hx hzero => ?_⟩
  have hnear := hmap x hx
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- A function with a nonzero right limit is locally nonzero from the right. -/
theorem RightLimit.LocallyNeZero
    (h_lim : RightLimit f x₀ L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Ioo x₀ (x₀ + δ) → f x ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun x hx hzero => ?_⟩
  have hnear := hmap x hx
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- A function with a nonzero limit at positive infinity is eventually nonzero. -/
theorem PosInftyLimit.EventuallyNeZero
    (h_lim : PosInftyLimit f L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ M > 0, ∀ x, ↑x ∈ Ioi M → f x ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨M, hM, hmap⟩
  refine ⟨M, hM, fun x hx hzero => ?_⟩
  have hnear := hmap x hx
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- A function with a nonzero limit at negative infinity is eventually nonzero. -/
theorem NegInftyLimit.EventuallyNeZero
    (h_lim : NegInftyLimit f L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ M > 0, ∀ x, ↑x ∈ Iio (-M) → f x ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨M, hM, hmap⟩
  refine ⟨M, hM, fun x hx hzero => ?_⟩
  have hnear := hmap x hx
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- A function with a nonzero limit at infinity is eventually nonzero on both tails. -/
theorem InftyLimit.EventuallyNeZero
    (h_lim : InftyLimit f L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ M > 0, (∀ x, ↑x ∈ Iio (-M) → f x ≠ 0) ∧
      (∀ x, ↑x ∈ Ioi M → f x ≠ 0)
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨M, hM, hneg, hpos⟩
  refine ⟨M, hM, ?_, ?_⟩
  · intro x hx hzero
    have hnear := hneg x hx
    rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
    exact lt_irrefl |L₁| hnear
  · intro x hx hzero
    have hnear := hpos x hx
    rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
    exact lt_irrefl |L₁| hnear

/-- Congruence of RFunction Limit -/
theorem FuncLimit.Congr
    (h_lim : FuncLimit f x₀ L₁)
    (h_congr : ∃ δ > 0,
      ∃ h_Df : Nbhd x₀ δ ⊆ Df,
      ∃ h_Dg : Nbhd x₀ δ ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Nbhd x₀ δ,
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : FuncLimit g x₀ L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, h_ε⟩
  rcases h_congr with ⟨δ, hδ, hGdom, heq⟩
  constructor
  · exact ⟨δ, hδ, hGdom⟩
  · intro ε h_ε'
    rcases h_ε ε h_ε' with ⟨η, hη, hmap⟩
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro x h_x
    have h_xδ : x ∈ Nbhd x₀ δ := by
      rcases h_x with ⟨h_xlo, h_xhi, h_xne⟩
      exact ⟨by linarith [min_le_left δ η],
        by linarith [min_le_left δ η], h_xne⟩
    rw [← heq x h_xδ]
    apply hmap x
    rcases h_x with ⟨h_xlo, h_xhi, h_xne⟩
    exact ⟨by linarith [min_le_right δ η],
      by linarith [min_le_right δ η], h_xne⟩-/

/-- Congruence of Left Limit -/
theorem LeftLimit.Congr
    (h_lim : LeftLimit f x₀ L₁)
    (h_congr : ∃ δ > 0,
      ∃ h_Df : Ioo (x₀ - δ) x₀ ⊆ Df,
      ∃ h_Dg : Ioo (x₀ - δ) x₀ ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Ioo (x₀ - δ) x₀,
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : LeftLimit g x₀ L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, h_ε⟩
  rcases h_congr with ⟨δ, hδ, hGdom, heq⟩
  constructor
  · exact ⟨δ, hδ, hGdom⟩
  · intro ε h_ε'
    rcases h_ε ε h_ε' with ⟨η, hη, hmap⟩
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro x h_x
    have h_xδ : x ∈ Ioo (x₀ - δ) x₀ := by
      constructor <;> linarith [h_x.1, h_x.2, min_le_left δ η]
    rw [← heq x h_xδ]
    exact hmap x (by
      constructor <;> linarith [h_x.1, h_x.2, min_le_right δ η])-/

/-- Congruence of Right Limit -/
theorem RightLimit.Congr
    (h_lim : RightLimit f x₀ L₁)
    (h_congr : ∃ δ > 0,
      ∃ h_Df : Ioo x₀ (x₀ + δ) ⊆ Df,
      ∃ h_Dg : Ioo x₀ (x₀ + δ) ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Ioo x₀ (x₀ + δ),
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : RightLimit g x₀ L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, h_ε⟩
  rcases h_congr with ⟨δ, hδ, hGdom, heq⟩
  constructor
  · exact ⟨δ, hδ, hGdom⟩
  · intro ε h_ε'
    rcases h_ε ε h_ε' with ⟨η, hη, hmap⟩
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro x h_x
    have h_xδ : x ∈ Ioo x₀ (x₀ + δ) := by
      constructor <;> linarith [h_x.1, h_x.2, min_le_left δ η]
    rw [← heq x h_xδ]
    exact hmap x (by
      constructor <;> linarith [h_x.1, h_x.2, min_le_right δ η])-/

/-- Congruence of Limit at Positive Infinity -/
theorem PosInftyLimit.Congr
    (h_lim : PosInftyLimit f L₁)
    (h_congr : ∃ M > 0,
      ∃ h_Df : Ioi M ⊆ Df,
      ∃ h_Dg : Ioi M ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Ioi M,
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : PosInftyLimit g L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, h_ε⟩
  rcases h_congr with ⟨M, hM, hGdom, heq⟩
  constructor
  · exact ⟨M, hM, hGdom⟩
  · intro ε h_ε'
    rcases h_ε ε h_ε' with ⟨K, hK, hmap⟩
    refine ⟨max M K, lt_of_lt_of_le hM (le_max_left M K), ?_⟩
    intro x h_x
    have h_xM : x ∈ Ioi M := by
      change M < x
      change max M K < x at h_x
      exact lt_of_le_of_lt (le_max_left M K) h_x
    rw [← heq x h_xM]
    apply hmap x
    change K < x
    change max M K < x at h_x
    exact lt_of_le_of_lt (le_max_right M K) h_x-/

/-- Congruence of Limit at Negative Infinity -/
theorem NegInftyLimit.Congr
    (h_lim : NegInftyLimit f L₁)
    (h_congr : ∃ M > 0,
      ∃ h_Df : Iio (-M) ⊆ Df,
      ∃ h_Dg : Iio (-M) ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Iio (-M),
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : NegInftyLimit g L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, h_ε⟩
  rcases h_congr with ⟨M, hM, hGdom, heq⟩
  constructor
  · exact ⟨M, hM, hGdom⟩
  · intro ε h_ε'
    rcases h_ε ε h_ε' with ⟨K, hK, hmap⟩
    refine ⟨max M K, lt_of_lt_of_le hM (le_max_left M K), ?_⟩
    intro x h_x
    have h_xM : x ∈ Iio (-M) := by
      change x < -M
      change x < -max M K at h_x
      linarith [le_max_left M K]
    rw [← heq x h_xM]
    apply hmap x
    change x < -K
    change x < -max M K at h_x
    linarith [le_max_right M K]-/

/-- Congruence of Limit at Infinity -/
theorem InftyLimit.Congr
    (h_lim : InftyLimit f L₁)
    (h_congr : ∃ M > 0,
      ∃ h_Df : Iio (-M) ∪ Ioi M ⊆ Df,
      ∃ h_Dg : Iio (-M) ∪ Ioi M ⊆ Dg,
        ∀ x : ℝ, ∀ h_x : x ∈ Iio (-M) ∪ Ioi M,
          f ⟨x, h_Df h_x⟩ = g ⟨x, h_Dg h_x⟩)
  : InftyLimit g L₁
:= sorry /-by
  rcases h_lim with ⟨hdom, hlim⟩
  rcases h_congr with ⟨M, hM, hGneg, hGpos, heqneg, heqpos⟩
  constructor
  · exact ⟨M, hM, hGneg, hGpos⟩
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨K, hK, hneg, hpos⟩
    refine ⟨max M K, lt_of_lt_of_le hM (le_max_left M K), ?_, ?_⟩
    · intro x h_x
      have h_xM : x ∈ Iio (-M) := by
        change x < -M
        change x < -max M K at h_x
        linarith [le_max_left M K]
      rw [← heqneg x h_xM]
      apply hneg x
      change x < -K
      change x < -max M K at h_x
      linarith [le_max_right M K]
    · intro x h_x
      have h_xM : x ∈ Ioi M := by
        change M < x
        change max M K < x at h_x
        exact lt_of_le_of_lt (le_max_left M K) h_x
      rw [← heqpos x h_xM]
      apply hpos x
      change K < x
      change max M K < x at h_x
      exact lt_of_le_of_lt (le_max_right M K) h_x-/
-/

theorem FuncLimit.toLeft
  : FuncLimit f x₀ L₁ → LeftLimit f x₀ L₁
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · rcases hdom with ⟨δ, hδ, hdom⟩
    exact ⟨δ, hδ, fun x h_x => hdom ⟨h_x.1, by linarith [h_x.2, hδ], ne_of_lt h_x.2⟩⟩
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨δ, hδ, hmap⟩
    exact ⟨δ, hδ, fun x h_x => hmap x ⟨h_x.1, by linarith [h_x.2, hδ], ne_of_lt h_x.2⟩⟩

theorem FuncLimit.toRight
  : FuncLimit f x₀ L₁ → RightLimit f x₀ L₁
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · rcases hdom with ⟨δ, hδ, hdom⟩
    exact ⟨δ, hδ, fun x h_x => hdom ⟨by linarith [h_x.1, hδ], h_x.2, ne_of_gt h_x.1⟩⟩
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨δ, hδ, hmap⟩
    exact ⟨δ, hδ, fun x h_x => hmap x ⟨by linarith [h_x.1, hδ], h_x.2, ne_of_gt h_x.1⟩⟩

theorem InftyLimit.toNeg
  : InftyLimit f L₁ → NegInftyLimit f L₁
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · sorry
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨M, hM, hneg, hpos⟩
    exact ⟨M, hM, hneg⟩

theorem InftyLimit.toPos
  : InftyLimit f L₁ → PosInftyLimit f L₁
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · sorry
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨M, hM, hneg, hpos⟩
    exact ⟨M, hM, hpos⟩

end

end Calculus_21
