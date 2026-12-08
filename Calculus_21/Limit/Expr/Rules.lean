/-
    «Calculus_21».Limit.Expr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs
import «Calculus_21».Limit.Rules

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
  : lim x₀ ((k : ℝ') • f : RFunction) =. the k * lim x₀ f
:= sorry

theorem LeftLimitExprRule.smul
  : lim₋ x₀ ((k : ℝ') • f : RFunction) =. the k * lim₋ x₀ f
:= sorry

theorem RightLimitExprRule.smul
  : lim₊ x₀ ((k : ℝ') • f : RFunction) =. the k * lim₊ x₀ f
:= sorry

theorem PosInftyLimitExprRule.smul
  : lim pos_infty ((k : ℝ') • f : RFunction) =. the k * lim pos_infty f
:= sorry

theorem NegInftyLimitExprRule.smul
  : lim neg_infty ((k : ℝ') • f : RFunction) =. the k * lim neg_infty f
:= sorry

theorem InftyLimitExprRule.smul
  : lim infty ((k : ℝ') • f : RFunction) =. the k * lim infty f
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
  : lim x₀ (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim x₀ f ^ the n
:= sorry

theorem LeftLimitExprRule.npow
  : lim₋ x₀ (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim₋ x₀ f ^ the n
:= sorry

theorem RightLimitExprRule.npow
  : lim₊ x₀ (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim₊ x₀ f ^ the n
:= sorry

theorem PosInftyLimitExprRule.npow
  : lim pos_infty (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim pos_infty f ^ the n
:= sorry

theorem NegInftyLimitExprRule.npow
  : lim neg_infty (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim neg_infty f ^ the n
:= sorry

theorem InftyLimitExprRule.npow
  : lim infty (f ^ ((n : ℝ) : ℝ') : RFunction) =. lim infty f ^ the n
:= sorry

/-
theorem SeqLimitExprRule.inv
  : limₙ a⁻¹ =. (limₙ a)⁻¹
:= sorry
-/

theorem FuncLimitExprRule.inv
  : lim x₀ (f⁻¹ : RFunction) =. (lim x₀ f)⁻¹
:= sorry

theorem LeftLimitExprRule.inv
  : lim₋ x₀ (f⁻¹ : RFunction) =. (lim₋ x₀ f)⁻¹
:= sorry

theorem RightLimitExprRule.inv
  : lim₊ x₀ (f⁻¹ : RFunction) =. (lim₊ x₀ f)⁻¹
:= sorry

theorem PosInftyLimitExprRule.inv
  : lim pos_infty (f⁻¹ : RFunction) =. (lim pos_infty f)⁻¹
:= sorry

theorem NegInftyLimitExprRule.inv
  : lim neg_infty (f⁻¹ : RFunction) =. (lim neg_infty f)⁻¹
:= sorry

theorem InftyLimitExprRule.inv
  : lim infty (f⁻¹ : RFunction) =. (lim infty f)⁻¹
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


open Lean.Elab.Tactic (evalTactic) in section

local elab "lim_smul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.smul
  | apply SeqLimitExprRule.smul'
  | apply FuncLimitExprRule.smul
  | apply FuncLimitExprRule.smul'
  | apply LeftLimitExprRule.smul
  | apply LeftLimitExprRule.smul'
  | apply RightLimitExprRule.smul
  | apply RightLimitExprRule.smul'
  | apply PosInftyLimitExprRule.smul
  | apply PosInftyLimitExprRule.smul'
  | apply NegInftyLimitExprRule.smul
  | apply NegInftyLimitExprRule.smul'
  | apply InftyLimitExprRule.smul
  | apply InftyLimitExprRule.smul'
)

macro "lim_smul" : tactic => `(tactic|
  first
  | lim_smul_rules
  | gcongr; all_goals lim_smul_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.smul` , `SeqLimitExprRule.smul'` ,
  `FuncLimitExprRule.smul` , `FuncLimitExprRule.smul'` ,
  `LeftLimitExprRule.smul` , `LeftLimitExprRule.smul'` ,
  `RightLimitExprRule.smul` , `RightLimitExprRule.smul'` ,
  `PosInftyLimitExprRule.smul` , `PosInftyLimitExprRule.smul'` ,
  `NegInftyLimitExprRule.smul` , `NegInftyLimitExprRule.smul'` ,
  `InftyLimitExprRule.smul` , `InftyLimitExprRule.smul'`"
)

script_macro «lim_smul» "lim_smul" => `(tactic| lim_smul)
script_info «lim_smul» {
  templates := [{
    lang := zh, tag := "数乘",
    content := ""
  }, {
    lang := en, tag := "Scalar Multiplication",
    content := ""
  }]
}

local elab "lim_add_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.add
  | apply FuncLimitExprRule.add
  | apply LeftLimitExprRule.add
  | apply RightLimitExprRule.add
  | apply PosInftyLimitExprRule.add
  | apply NegInftyLimitExprRule.add
  | apply InftyLimitExprRule.add
)

macro "lim_add" : tactic => `(tactic|
  first
  | lim_add_rules
  | gcongr; all_goals lim_add_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.add` ,
  `FuncLimitExprRule.add` ,
  `LeftLimitExprRule.add` ,
  `RightLimitExprRule.add` ,
  `PosInftyLimitExprRule.add` ,
  `NegInftyLimitExprRule.add` ,
  `InftyLimitExprRule.add`"
)

script_macro «lim_add» "lim_add" => `(tactic| lim_add)
script_info «lim_add» {
  templates := [{
    lang := zh, tag := "加法",
    content := ""
  }, {
    lang := en, tag := "Addition",
    content := ""
  }]
}

local elab "lim_neg_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.neg
  | apply FuncLimitExprRule.neg
  | apply LeftLimitExprRule.neg
  | apply RightLimitExprRule.neg
  | apply PosInftyLimitExprRule.neg
  | apply NegInftyLimitExprRule.neg
  | apply InftyLimitExprRule.neg
)

macro "lim_neg" : tactic => `(tactic|
  first
  | lim_neg_rules
  | gcongr; all_goals lim_neg_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.neg` ,
  `FuncLimitExprRule.neg` ,
  `LeftLimitExprRule.neg` ,
  `RightLimitExprRule.neg` ,
  `PosInftyLimitExprRule.neg` ,
  `NegInftyLimitExprRule.neg` ,
  `InftyLimitExprRule.neg`"
)

script_macro «lim_neg» "lim_neg" => `(tactic| lim_neg)
script_info «lim_neg» {
  templates := [{
    lang := zh, tag := "取负",
    content := ""
  }, {
    lang := en, tag := "Negation",
    content := ""
  }]
}

local elab "lim_sub_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.sub
  | apply FuncLimitExprRule.sub
  | apply LeftLimitExprRule.sub
  | apply RightLimitExprRule.sub
  | apply PosInftyLimitExprRule.sub
  | apply NegInftyLimitExprRule.sub
  | apply InftyLimitExprRule.sub
)

macro "lim_sub" : tactic => `(tactic|
  first
  | lim_sub_rules
  | gcongr; all_goals lim_sub_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.sub` ,
  `FuncLimitExprRule.sub` ,
  `LeftLimitExprRule.sub` ,
  `RightLimitExprRule.sub` ,
  `PosInftyLimitExprRule.sub` ,
  `NegInftyLimitExprRule.sub` ,
  `InftyLimitExprRule.sub`"
)

script_macro «lim_sub» "lim_sub" => `(tactic| lim_sub)
script_info «lim_sub» {
  templates := [{
    lang := zh, tag := "减法",
    content := ""
  }, {
    lang := en, tag := "Subtraction",
    content := ""
  }]
}

local elab "lim_mul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.mul
  | apply FuncLimitExprRule.mul
  | apply LeftLimitExprRule.mul
  | apply RightLimitExprRule.mul
  | apply PosInftyLimitExprRule.mul
  | apply NegInftyLimitExprRule.mul
  | apply InftyLimitExprRule.mul
)

macro "lim_mul" : tactic => `(tactic|
  first
  | lim_mul_rules
  | gcongr; all_goals lim_mul_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.mul` ,
  `FuncLimitExprRule.mul` ,
  `LeftLimitExprRule.mul` ,
  `RightLimitExprRule.mul` ,
  `PosInftyLimitExprRule.mul` ,
  `NegInftyLimitExprRule.mul` ,
  `InftyLimitExprRule.mul`"
)

script_macro «lim_mul» "lim_mul" => `(tactic| lim_mul)
script_info «lim_mul» {
  templates := [{
    lang := zh, tag := "乘法",
    content := ""
  }, {
    lang := en, tag := "Multiplication",
    content := ""
  }]
}

local elab "lim_npow_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.npow
  | apply FuncLimitExprRule.npow
  | apply LeftLimitExprRule.npow
  | apply RightLimitExprRule.npow
  | apply PosInftyLimitExprRule.npow
  | apply NegInftyLimitExprRule.npow
  | apply InftyLimitExprRule.npow
)

macro "lim_npow" : tactic => `(tactic|
  first
  | lim_npow_rules
  | gcongr; all_goals lim_npow_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.npow` ,
  `FuncLimitExprRule.npow` ,
  `LeftLimitExprRule.npow` ,
  `RightLimitExprRule.npow` ,
  `PosInftyLimitExprRule.npow` ,
  `NegInftyLimitExprRule.npow` ,
  `InftyLimitExprRule.npow`"
)

script_macro «lim_npow» "lim_npow" => `(tactic| lim_npow)
script_info «lim_npow» {
  templates := [{
    lang := zh, tag := "自然数幂",
    content := ""
  }, {
    lang := en, tag := "Natural Number Power",
    content := ""
  }]
}

local elab "lim_inv_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.inv
  | apply FuncLimitExprRule.inv
  | apply LeftLimitExprRule.inv
  | apply RightLimitExprRule.inv
  | apply PosInftyLimitExprRule.inv
  | apply NegInftyLimitExprRule.inv
  | apply InftyLimitExprRule.inv
)

macro "lim_inv" : tactic => `(tactic|
  first
  | lim_inv_rules
  | gcongr; all_goals lim_inv_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.inv` ,
  `FuncLimitExprRule.inv` ,
  `LeftLimitExprRule.inv` ,
  `RightLimitExprRule.inv` ,
  `PosInftyLimitExprRule.inv` ,
  `NegInftyLimitExprRule.inv` ,
  `InftyLimitExprRule.inv`"
)

script_macro «lim_inv» "lim_inv" => `(tactic| lim_inv)
script_info «lim_inv» {
  templates := [{
    lang := zh, tag := "倒数",
    content := ""
  }, {
    lang := en, tag := "Reciprocal",
    content := ""
  }]
}

local elab "lim_div_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply SeqLimitExprRule.div
  | apply FuncLimitExprRule.div
  | apply LeftLimitExprRule.div
  | apply RightLimitExprRule.div
  | apply PosInftyLimitExprRule.div
  | apply NegInftyLimitExprRule.div
  | apply InftyLimitExprRule.div
)

macro "lim_div" : tactic => `(tactic|
  first
  | lim_div_rules
  | gcongr; all_goals lim_div_rules
  | fail "Failed to apply:
  `SeqLimitExprRule.div` ,
  `FuncLimitExprRule.div` ,
  `LeftLimitExprRule.div` ,
  `RightLimitExprRule.div` ,
  `PosInftyLimitExprRule.div` ,
  `NegInftyLimitExprRule.div` ,
  `InftyLimitExprRule.div`"
)

script_macro «lim_div» "lim_div" => `(tactic| lim_div)
script_info «lim_div» {
  templates := [{
    lang := zh, tag := "除法",
    content := ""
  }, {
    lang := en, tag := "Division",
    content := ""
  }]
}

end
