/-
    «Calculus_21».Limit.Expr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Algebra

open Calculus_21


/-! # Properties of Limit Expression -/

open Classical in section
variable /-{a b : ℕ → ℝ}-/ {f g : RFunction} {x₀ : ℝ}

private lemma generic_congr {C P N U : Prop} {C' P' N' U' : Prop}
    [laws : GenericLimitExprLaws C P N U] [laws' : GenericLimitExprLaws C' P' N' U']
    (hC : C ↔ C') (hP : P ↔ P') (hN : N ↔ N') (hU : U ↔ U')
    (hevC : ∀ h h', laws.evC h = laws'.evC h')
  : GenericLimitExpr C P N U = GenericLimitExpr C' P' N' U'
:= sorry

/-
/-- Congruence of RSequence Limit (Expression) -/
theorem SeqLimitExprRule.ncongr
    (h_congr : ∃ N : ℕ, ∀ n > N, a n = b n)
  : limₙ a = limₙ b
:= sorry
-/

/-- Congruence of RFunction Limit (Expression) -/
theorem FuncLimitExprRule.ncongr
    (h_congr : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x = g x)
  : lim x₀ f = lim x₀ g
:= sorry

/-- Congruence of Left Limit (Expression) -/
theorem LeftLimitExprRule.ncongr
    (h_congr : ∃ δ > 0, ∀ x ∈ Ioo (x₀ - δ) x₀, f x = g x)
  : lim₋ x₀ f = lim₋ x₀ g
:= sorry

/-- Congruence of Right Limit (Expression) -/
theorem RightLimitExprRule.ncongr
    (h_congr : ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), f x = g x)
  : lim₊ x₀ f = lim₊ x₀ g
:= sorry

/-- Congruence of Limit at Positive Infinity (Expression) -/
theorem PosInftyLimitExprRule.ncongr
    (h_congr : ∃ M > 0, ∀ x ∈ Ioi M, f x = g x)
  : lim pos_infty f = lim pos_infty g
:= sorry

/-- Congruence of Limit at Negative Infinity (Expression) -/
theorem NegInftyLimitExprRule.ncongr
    (h_congr : ∃ M > 0, ∀ x ∈ Iio (-M), f x = g x)
  : lim neg_infty f = lim neg_infty g
:= sorry

/-- Congruence of Limit at Infinity (Expression) -/
theorem InftyLimitExprRule.ncongr
    (h_congr : ∃ M > 0, (∀ x ∈ Iio (-M), f x = g x) ∧ (∀ x ∈ Ioi M, f x = g x))
  : lim infty f = lim infty g
:= sorry

end


/-! # Basic Rules of Limit Calculation -/

section
variable /-{a b : ℕ → ℝ}-/ {f g : RFunction} {n : ℕ} {k x₀ : ℝ}
local notation (priority := high) "the" => LimitValue.finite

/-
theorem SeqLimitExprRule.smul
  : limₙ ((k : ℝ') • a) =. the k * limₙ a
:= sorry
-/

theorem FuncLimitExprRule.smul
  : lim x₀ ((k : ℝ') • f) =. the k * lim x₀ f
:= sorry

theorem LeftLimitExprRule.smul
  : lim₋ x₀ ((k : ℝ') • f) =. the k * lim₋ x₀ f
:= sorry

theorem RightLimitExprRule.smul
  : lim₊ x₀ ((k : ℝ') • f) =. the k * lim₊ x₀ f
:= sorry

theorem PosInftyLimitExprRule.smul
  : lim pos_infty ((k : ℝ') • f) =. the k * lim pos_infty f
:= sorry

theorem NegInftyLimitExprRule.smul
  : lim neg_infty ((k : ℝ') • f) =. the k * lim neg_infty f
:= sorry

theorem InftyLimitExprRule.smul
  : lim infty ((k : ℝ') • f) =. the k * lim infty f
:= sorry

/-
/-
theorem SeqLimitExprRule.smul'
  : limₙ (rfun n ↦ a n * k) =. the k * limₙ a
:= sorry
-/

theorem FuncLimitExprRule.smul'
  : (lim x₀ (rfun x ↦ f x * k)) =. the k * lim x₀ f
:= sorry

theorem LeftLimitExprRule.smul'
  : (lim₋ x₀ rfun x ↦ f x * k) =. the k * lim₋ x₀ f
:= sorry

theorem RightLimitExprRule.smul'
  : (lim₊ x₀ rfun x ↦ f x * k) =. the k * lim₊ x₀ f
:= sorry

theorem PosInftyLimitExprRule.smul'
  : (lim pos_infty rfun x ↦ f x * k) =. the k * lim pos_infty f
:= sorry

theorem NegInftyLimitExprRule.smul'
  : (lim neg_infty rfun x ↦ f x * k) =. the k * lim neg_infty f
:= sorry

theorem InftyLimitExprRule.smul'
  : (lim infty rfun x ↦ f x * k) =. the k * lim infty f
:= sorry
-/

/-
theorem SeqLimitExprRule.add
  : limₙ (a + b) =. limₙ a + limₙ b
:= sorry
-/

theorem FuncLimitExprRule.add
  : lim x₀ (f + g) =. lim x₀ f + lim x₀ g
:= sorry

theorem LeftLimitExprRule.add
  : lim₋ x₀ (f + g) =. lim₋ x₀ f + lim₋ x₀ g
:= sorry

theorem RightLimitExprRule.add
  : lim₊ x₀ (f + g) =. lim₊ x₀ f + lim₊ x₀ g
:= sorry

theorem PosInftyLimitExprRule.add
  : lim pos_infty (f + g) =. lim pos_infty f + lim pos_infty g
:= sorry

theorem NegInftyLimitExprRule.add
  : lim neg_infty (f + g) =. lim neg_infty f + lim neg_infty g
:= sorry

theorem InftyLimitExprRule.add
  : lim infty (f + g) =. lim infty f + lim infty g
:= sorry

/-
theorem SeqLimitExprRule.neg
  : limₙ (-a) =. - limₙ a
:= sorry
-/

theorem FuncLimitExprRule.neg
  : lim x₀ (-f) =. - lim x₀ f
:= sorry

theorem LeftLimitExprRule.neg
  : lim₋ x₀ (-f) =. - lim₋ x₀ f
:= sorry

theorem RightLimitExprRule.neg
  : lim₊ x₀ (-f) =. - lim₊ x₀ f
:= sorry

theorem PosInftyLimitExprRule.neg
  : lim pos_infty (-f) =. - lim pos_infty f
:= sorry

theorem NegInftyLimitExprRule.neg
  : lim neg_infty (-f) =. - lim neg_infty f
:= sorry

theorem InftyLimitExprRule.neg
  : lim infty (-f) =. - lim infty f
:= sorry

/-
theorem SeqLimitExprRule.sub
  : limₙ (a - b) =. limₙ a - limₙ b
:= sorry
-/

theorem FuncLimitExprRule.sub
  : lim x₀ (f - g) =. lim x₀ f - lim x₀ g
:= sorry

theorem LeftLimitExprRule.sub
  : lim₋ x₀ (f - g) =. lim₋ x₀ f - lim₋ x₀ g
:= sorry

theorem RightLimitExprRule.sub
  : lim₊ x₀ (f - g) =. lim₊ x₀ f - lim₊ x₀ g
:= sorry

theorem PosInftyLimitExprRule.sub
  : lim pos_infty (f - g) =. lim pos_infty f - lim pos_infty g
:= sorry

theorem NegInftyLimitExprRule.sub
  : lim neg_infty (f - g) =. lim neg_infty f - lim neg_infty g
:= sorry

theorem InftyLimitExprRule.sub
  : lim infty (f - g) =. lim infty f - lim infty g
:= sorry

/-
theorem SeqLimitExprRule.mul
  : limₙ (a * b) =. limₙ a * limₙ b
:= sorry
-/

theorem FuncLimitExprRule.mul
  : lim x₀ (f * g) =. lim x₀ f * lim x₀ g
:= sorry

theorem LeftLimitExprRule.mul
  : lim₋ x₀ (f * g) =. lim₋ x₀ f * lim₋ x₀ g
:= sorry

theorem RightLimitExprRule.mul
  : lim₊ x₀ (f * g) =. lim₊ x₀ f * lim₊ x₀ g
:= sorry

theorem PosInftyLimitExprRule.mul
  : lim pos_infty (f * g) =. lim pos_infty f * lim pos_infty g
:= sorry

theorem NegInftyLimitExprRule.mul
  : lim neg_infty (f * g) =. lim neg_infty f * lim neg_infty g
:= sorry

theorem InftyLimitExprRule.mul
  : lim infty (f * g) =. lim infty f * lim infty g
:= sorry

/-
theorem SeqLimitExprRule.npow
  : limₙ (a ^ n) =. limₙ a ^ the n
:= sorry
-/

theorem FuncLimitExprRule.npow
  : lim x₀ (f ^ ((n : ℝ) : ℝ')) =. lim x₀ f ^ the n
:= sorry

theorem LeftLimitExprRule.npow
  : lim₋ x₀ (f ^ ((n : ℝ) : ℝ')) =. lim₋ x₀ f ^ the n
:= sorry

theorem RightLimitExprRule.npow
  : lim₊ x₀ (f ^ ((n : ℝ) : ℝ')) =. lim₊ x₀ f ^ the n
:= sorry

theorem PosInftyLimitExprRule.npow
  : lim pos_infty (f ^ ((n : ℝ) : ℝ')) =. lim pos_infty f ^ the n
:= sorry

theorem NegInftyLimitExprRule.npow
  : lim neg_infty (f ^ ((n : ℝ) : ℝ')) =. lim neg_infty f ^ the n
:= sorry

theorem InftyLimitExprRule.npow
  : lim infty (f ^ ((n : ℝ) : ℝ')) =. lim infty f ^ the n
:= sorry

/-
theorem SeqLimitExprRule.inv
  : limₙ a⁻¹ =. (limₙ a)⁻¹
:= sorry
-/

theorem FuncLimitExprRule.inv
  : lim x₀ f⁻¹ =. (lim x₀ f)⁻¹
:= sorry

theorem LeftLimitExprRule.inv
  : lim₋ x₀ f⁻¹ =. (lim₋ x₀ f)⁻¹
:= sorry

theorem RightLimitExprRule.inv
  : lim₊ x₀ f⁻¹ =. (lim₊ x₀ f)⁻¹
:= sorry

theorem PosInftyLimitExprRule.inv
  : lim pos_infty f⁻¹ =. (lim pos_infty f)⁻¹
:= sorry

theorem NegInftyLimitExprRule.inv
  : lim neg_infty f⁻¹ =. (lim neg_infty f)⁻¹
:= sorry

theorem InftyLimitExprRule.inv
  : lim infty f⁻¹ =. (lim infty f)⁻¹
:= sorry

/-
theorem SeqLimitExprRule.div
  : limₙ (a / b) =. limₙ a / limₙ b
:= sorry
-/

theorem FuncLimitExprRule.div
  : lim x₀ (f / g) =. lim x₀ f / lim x₀ g
:= sorry

theorem LeftLimitExprRule.div
  : lim₋ x₀ (f / g) =. lim₋ x₀ f / lim₋ x₀ g
:= sorry

theorem RightLimitExprRule.div
  : lim₊ x₀ (f / g) =. lim₊ x₀ f / lim₊ x₀ g
:= sorry

theorem PosInftyLimitExprRule.div
  : lim pos_infty (f / g) =. lim pos_infty f / lim pos_infty g
:= sorry

theorem NegInftyLimitExprRule.div
  : lim neg_infty (f / g) =. lim neg_infty f / lim neg_infty g
:= sorry

theorem InftyLimitExprRule.div
  : lim infty (f / g) =. lim infty f / lim infty g
:= sorry

theorem LeftLimitExprRule.fromFuncLimitExpr
  : lim₋ x₀ f =? lim x₀ f
:= sorry

theorem RightLimitExprRule.fromFuncLimitExpr
  : lim₊ x₀ f =? lim x₀ f
:= sorry

theorem PosInftyLimitExpr.fromInftyLimitExpr
  : lim +∞ f =? lim ∞ f
:= sorry

theorem NegInftyLimitExpr.fromInftyLimitExpr
  : lim -∞ f =? lim ∞ f
:= sorry

/-
/-- Squeeze Theorem for RSequence Limit (Expression) -/
theorem SeqLimitExprRule.Squeeze {a b c : ℕ → ℝ} {A : LimitValue}
    (h_sqz : ∃ N : ℕ, ∀ n > N, a n ≤ b n ∧ b n ≤ c n)
  : limₙ a =. A ∧ limₙ c =. A → limₙ b =. A
:= sorry
-/

/-- Squeeze Theorem for RFunction Limit (Expression) -/
theorem FuncLimitExprRule.Squeeze {f g h : RFunction} {A : LimitValue}
    (h_sqz : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≤ g x ∧ g x ≤ h x)
  : lim x₀ f =. A ∧ lim x₀ h =. A → lim x₀ g =. A
:= sorry

end
