/-
    «Calculus_21».Limit.Defs.Func
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude.Nbhd
import «Calculus_21».Prelude.RFunction


namespace Calculus_21

#page title { Function Limits }

#page sub title { Function Limit }

section
variable (f : RFunction) (x₀ L : ℝ)

/-- The limit of real-valued function `f` at `x₀` is `L`. -/
#page def FuncLimit : Prop :=
  (∃ δ > 0, Nbhd x₀ δ ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Nbhd x₀ δ, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info FuncLimit {
  templates := [
    "converge" | zh =>
      template% { "函数" arg(0) "在" arg(1) "处收敛于" arg(2) }
  ]
}

/-- Real-valued function `f` converges at `x₀`. -/
def RFunction.convergesAt : Prop :=
  ∃ L : ℝ, FuncLimit f x₀ L

decl_info RFunction.convergesAt {
  templates := [
    "converge" | zh =>
      template% { "函数" arg(0) "在" arg(1) "处收敛" }
  ]
}

/-- Real-valued function `f` diverges at `x₀`. -/
def RFunction.divergesAt : Prop :=
  ¬ f.convergesAt x₀

decl_info RFunction.divergesAt {
  templates := [
    "diverge" | zh =>
      template% { "函数" arg(0) "在" arg(1) "处发散" }
  ]
}

end

section
variable {f : RFunction} {x₀ L L₁ L₂ : ℝ}

#page theorem FuncLimit.unique {L₁ L₂ : ℝ}
  : FuncLimit f x₀ L₁ → FuncLimit f x₀ L₂ → L₁ = L₂
:= sorry

#page theorem RFunction.convergesAt.locallyBounded
  : f.convergesAt x₀ → f.isLocallyBounded x₀
:= sorry

#page theorem FuncLimit.locallyPos
    (h_L : L > 0)
    (h_lim : FuncLimit f x₀ L)
  : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x > 0
:= sorry

theorem FuncLimit.locallyNeg
    (h_L : L < 0)
    (h_lim : FuncLimit f x₀ L)
  : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x < 0
:= sorry

theorem FuncLimit.locallyNonzero
    (h_L : L ≠ 0)
    (h_lim : FuncLimit f x₀ L)
  : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ 0
:= sorry

#page theorem FuncLimit.ncongr {g : RFunction} (δ : Ioi 0)
    (h_lim : FuncLimit f x₀ L)
    (h_nbhd : Nbhd x₀ δ ⊆ g.domain)
    (h_congr : ∀ x ∈ Nbhd x₀ δ, f x = g x)
  : FuncLimit g x₀ L
:= sorry

end


#page sub title { Left Limit & Right Limit }

section
variable (f : RFunction) (x₀ L : ℝ)

/-- The left limit of real-valued function `f` at `x₀` is `L`. -/
#page def LeftLimit : Prop :=
  (∃ δ > 0, Ioo (x₀ - δ) x₀ ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo (x₀ - δ) x₀, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info LeftLimit {
  templates := [
    "limit" | zh =>
      template% { "函数" arg(0) "在" arg(1) "处的左极限为" arg(2) }
  ]
}

def RFunction.leftConvergesAt : Prop :=
  ∃ L : ℝ, LeftLimit f x₀ L

def RFunction.leftDivergesAt : Prop :=
  ¬ f.leftConvergesAt x₀

/-- The right limit of real-valued function `f` at `x₀` is `L`. -/
#page def RightLimit : Prop :=
  (∃ δ > 0, Ioo x₀ (x₀ + δ) ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ Ioo x₀ (x₀ + δ), ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info RightLimit {
  templates := [
    "limit" | zh =>
      template% { "函数" arg(0) "在" arg(1) "处的右极限为" arg(2) }
  ]
}

def RFunction.rightConvergesAt : Prop :=
  ∃ L : ℝ, RightLimit f x₀ L

def RFunction.rightDivergesAt : Prop :=
  ¬ f.rightConvergesAt x₀

end

section
variable {f : RFunction} {x₀ L L₁ L₂ : ℝ}

#page theorem FuncLimit.toLeft
  : FuncLimit f x₀ L → LeftLimit f x₀ L
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · rcases hdom with ⟨δ, hδ, hdom⟩
    exact ⟨δ, hδ, fun x h_x => hdom ⟨h_x.1, by linarith [h_x.2, hδ], ne_of_lt h_x.2⟩⟩
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨δ, hδ, hmap⟩
    exact ⟨δ, hδ, fun x h_x => hmap x ⟨h_x.1, by linarith [h_x.2, hδ], ne_of_lt h_x.2⟩⟩

#page theorem FuncLimit.toRight
  : FuncLimit f x₀ L → RightLimit f x₀ L
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · rcases hdom with ⟨δ, hδ, hdom⟩
    exact ⟨δ, hδ, fun x h_x => hdom ⟨by linarith [h_x.1, hδ], h_x.2, ne_of_gt h_x.1⟩⟩
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨δ, hδ, hmap⟩
    exact ⟨δ, hδ, fun x h_x => hmap x ⟨by linarith [h_x.1, hδ], h_x.2, ne_of_gt h_x.1⟩⟩

theorem LeftLimit.unique
    (h₁ : LeftLimit f x₀ L₁) (h₂ : LeftLimit f x₀ L₂)
  : L₁ = L₂
:= sorry

theorem RightLimit.unique
    (h₁ : RightLimit f x₀ L₁) (h₂ : RightLimit f x₀ L₂)
  : L₁ = L₂
:= sorry

theorem LeftLimit.ncongr {g : RFunction} (δ : Ioi 0)
    (h_lim : LeftLimit f x₀ L)
    (h_nbhd : Ioo (x₀ - δ) x₀ ⊆ g.domain)
    (h_congr : ∀ x ∈ Ioo (x₀ - δ) x₀, f x = g x)
  : LeftLimit g x₀ L
:= sorry

theorem RightLimit.ncongr {g : RFunction} (δ : Ioi 0)
    (h_lim : RightLimit f x₀ L)
    (h_nbhd : Ioo x₀ (x₀ + δ) ⊆ g.domain)
    (h_congr : ∀ x ∈ Ioo x₀ (x₀ + δ), f x = g x)
  : RightLimit g x₀ L
:= sorry

theorem LeftLimit.LocallyNeZero
    (h_lim : LeftLimit f x₀ L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Ioo (x₀ - δ) x₀ → f x ≠ 0
:= sorry

theorem RightLimit.LocallyNeZero
    (h_lim : RightLimit f x₀ L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ δ > 0, ∀ x, ↑x ∈ Ioo x₀ (x₀ + δ) → f x ≠ 0
:= sorry

end


#page sub title { Limits at Positive Infinity & Negative Infinity }

section
variable (f : RFunction) (L : ℝ)

/-- The limit of real-valued function `f` at positive infinity is `L`. -/
#page def PosInftyLimit : Prop :=
  (∃ M > 0, Ioi M ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      ∀ x ∈ Ioi M, ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info PosInftyLimit {
  templates := [
    "limit" | zh =>
      template% { "函数" arg(0) "在正无穷处的极限为" arg(1) }
  ]
}

def RFunction.convergesAtPosInfty : Prop :=
  ∃ L : ℝ, PosInftyLimit f L

def RFunction.divergesAtPosInfty : Prop :=
  ¬ f.convergesAtPosInfty

/-- The limit of real-valued function `f` at negative infinity is `L`. -/
#page def NegInftyLimit : Prop :=
  (∃ M > 0, Iio (-M) ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      ∀ x ∈ Iio (-M), ↑(L - ε) < f x ∧ f x < ↑(L + ε))

decl_info NegInftyLimit {
  templates := [
    "limit" | zh =>
      template% { "函数" arg(0) "在负无穷处的极限为" arg(1) }
  ]
}

def RFunction.convergesAtNegInfty : Prop :=
  ∃ L : ℝ, NegInftyLimit f L

def RFunction.divergesAtNegInfty : Prop :=
  ¬ f.convergesAtNegInfty

/-- The limit of real-valued function `f` at infinity is `L`. -/
#page def InftyLimit : Prop :=
  (∃ M > 0, Iio (-M) ∪ Ioi M ⊆ f.domain)
  ∧ (∀ ε > 0, ∃ M > 0,
      (∀ x ∈ Iio (-M), ↑(L - ε) < f x ∧ f x < ↑(L + ε))
      ∧ (∀ x ∈ Ioi M, ↑(L - ε) < f x ∧ f x < ↑(L + ε)))

decl_info InftyLimit {
  templates := [
    "limit" | zh =>
      template% { "函数" arg(0) "在无穷远处的极限为" arg(1) }
  ]
}

def RFunction.convergesAtInfty : Prop :=
  ∃ L : ℝ, InftyLimit f L

def RFunction.divergesAtInfty : Prop :=
  ¬ f.convergesAtInfty

end

section
variable {f : RFunction} {L L₁ L₂ : ℝ}

#page theorem InftyLimit.toNeg
  : InftyLimit f L → NegInftyLimit f L
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · sorry
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨M, hM, hneg, hpos⟩
    exact ⟨M, hM, hneg⟩

#page theorem InftyLimit.toPos
  : InftyLimit f L → PosInftyLimit f L
:= by
  intro ⟨hdom, hlim⟩
  constructor
  · sorry
  · intro ε h_ε
    rcases hlim ε h_ε with ⟨M, hM, hneg, hpos⟩
    exact ⟨M, hM, hpos⟩

theorem PosInftyLimit.unique
    (h₁ : PosInftyLimit f L₁) (h₂ : PosInftyLimit f L₂)
  : L₁ = L₂
:= sorry

theorem NegInftyLimit.unique
    (h₁ : NegInftyLimit f L₁) (h₂ : NegInftyLimit f L₂)
  : L₁ = L₂
:= sorry

theorem InftyLimit.unique
    (h₁ : InftyLimit f L₁) (h₂ : InftyLimit f L₂)
  : L₁ = L₂
:= sorry

theorem RFunction.convergesAtPosInfty.locallyBounded
    (h_conv : f.convergesAtPosInfty)
  : f.isLocallyBoundedAtPosInfty
:= sorry

theorem RFunction.convergesAtNegInfty.locallyBounded
    (h_conv : f.convergesAtNegInfty)
  : f.isLocallyBoundedAtNegInfty
:= sorry

theorem PosInftyLimit.locallyNonzero
    (h_lim : PosInftyLimit f L) (h_L : L ≠ 0)
  : ∃ M > 0, ∀ x, ↑x ∈ Ioi M → f x ≠ 0
:= sorry

theorem NegInftyLimit.locallyNonzero
    (h_lim : NegInftyLimit f L) (h_L : L ≠ 0)
  : ∃ M > 0, ∀ x, ↑x ∈ Iio (-M) → f x ≠ 0
:= sorry

theorem InftyLimit.locallyNonzero
    (h_lim : InftyLimit f L) (h_L : L ≠ 0)
  : ∃ M > 0, (∀ x, ↑x ∈ Iio (-M) → f x ≠ 0) ∧
      (∀ x, ↑x ∈ Ioi M → f x ≠ 0)
:= sorry

theorem PosInftyLimit.ncongr {g : RFunction} (M : Ioi 0)
    (h_lim : PosInftyLimit f L)
    (h_nbhd : Ioi M ⊆ g.domain)
    (h_congr : ∀ x ∈ Ioi M, f x = g x)
  : PosInftyLimit g L
:= sorry

theorem NegInftyLimit.ncongr {g : RFunction} (M : Ioi 0)
    (h_lim : NegInftyLimit f L)
    (h_nbhd : Iio (-M) ⊆ g.domain)
    (h_congr : ∀ x ∈ Iio (-M), f x = g x)
  : NegInftyLimit g L
:= sorry

theorem InftyLimit.ncongr {g : RFunction} (M : Ioi 0)
    (h_lim : InftyLimit f L)
    (h_nbhd : Iio (-M) ∪ Ioi M ⊆ g.domain)
    (h_congr : ∀ x ∈ Iio (-M) ∪ Ioi M, f x = g x)
  : InftyLimit g L
:= sorry

end

end Calculus_21
