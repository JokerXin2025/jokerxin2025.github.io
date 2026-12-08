/-
    «Calculus_21».Limit.Infinitesimal.AsymptoticRules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs


namespace Calculus_21.AsymptoticExprRule
variable {x₀ k : ℝ} {f g h : RFunction}

theorem princ_split_add
  : asy_at x₀ => princ (f + g) =. f + g
:= sorry

theorem princ_split_neg
  : asy_at x₀ => princ (-f) =. -f
:= sorry

theorem princ_split_sub
  : asy_at x₀ => princ (f - g) =. f - g
:= sorry

theorem princ_split_mul
  : asy_at x₀ => princ (f * g) =. f * g
:= sorry

theorem princ_split_div
  : asy_at x₀ => princ (f / g) =. f / g
:= sorry

theorem littleO_zero
  : asy_at x₀ => princ 0 =. o(f)
:= sorry

theorem littleO_neg
  : asy_at x₀ => - o(f) =. o(f)
:= sorry

theorem littleO_smul
  : asy_at x₀ => k • o(f) =. o(f)
:= sorry

theorem littleO_addSelf
  : asy_at x₀ => o(f) + o(f) =. o(f)
:= sorry

theorem littleO_subSelf
  : asy_at x₀ => o(f) - o(f) =. o(f)
:= sorry

theorem littleO_add_littleO
    (h_pos : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≥ 0 ∧ g x ≥ 0)
  : asy_at x₀ => o(f) + o(g) =. o(f + g)
:= sorry

theorem littleO_add!_littleO
  : asy_at x₀ => o(f) + o(g) =. o(fun x ↦ Real'.abs (f x) + Real'.abs (g x))
:= sorry

theorem littleO_mul_littleO
  : asy_at x₀ => o(f) * o(g) =. o(f * g)
:= sorry

theorem littleO_npow {n : ℕ} (h_n : n > 0)
  : asy_at x₀ => o(f) ^ n =. o(f ^ ↑ₙ n)
:= sorry

theorem princ_mul_littleO
  : asy_at x₀ => f * o(g) =. o(f * g)
:= sorry

theorem littleO_mul_princ
  : asy_at x₀ => o(f) * g =. o(f * g)
:= sorry

theorem littleO_div_princ
  : asy_at x₀ => o(f) / g =. o(f / g)
:= sorry

theorem littleO_transform
  : asy_at x₀ => princ f =. O(g) → o(f) =. o(g)
:= sorry

theorem littleO_absorbAdd
  : asy_at x₀ => princ f =. o(g) → o(f) + o(g) =. o(g)
:= sorry

theorem littleO_absorbAdd'
  : asy_at x₀ => princ f =. o(g) → o(f) + o(g) =. o(g)
:= sorry

theorem littleO_transpose
  : asy_at x₀ => princ f =. g + o(h) ↔ princ (f - g) =. o(h)
:= sorry

theorem bigO_zero
  : asy_at x₀ => princ 0 =. O(f)
:= sorry

theorem bigO_self
  : asy_at x₀ => princ f =. O(f)
:= sorry

theorem bigO_neg
  : asy_at x₀ => - O(f) =. O(f)
:= sorry

theorem bigO_smul
  : asy_at x₀ => k • O(f) =. O(f)
:= sorry

theorem bigO_addSelf
  : asy_at x₀ => O(f) + O(f) =. O(f)
:= sorry

theorem bigO_subSelf
  : asy_at x₀ => O(f) - O(f) =. O(f)
:= sorry

theorem bigO_add_bigO
    (h_pos : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≥ 0 ∧ g x ≥ 0)
  : asy_at x₀ => O(f) + O(g) =. O(f + g)
:= sorry

theorem bigO_add!_bigO
  : asy_at x₀ => O(f) + O(g) =. O(fun x ↦ Real'.abs (f x) + Real'.abs (g x))
:= sorry

theorem bigO_mul_bigO
  : asy_at x₀ => O(f) * O(g) =. O(f * g)
:= sorry

theorem bigO_npow {n : ℕ}
  : asy_at x₀ => O(f) ^ n =. O(f ^ ↑ₙ n)
:= sorry

theorem princ_mul_bigO
  : asy_at x₀ => f * O(g) =. O(f * g)
:= sorry

theorem bigO_mul_princ
  : asy_at x₀ => O(f) * g =. O(f * g)
:= sorry

theorem bigO_div_princ
  : asy_at x₀ => O(f) / g =. O(f / g)
:= sorry

theorem bigO_transform
  : asy_at x₀ => princ f =. O(g) → O(f) =. O(g)
:= sorry

theorem littleO_weaken
  : asy_at x₀ => o(f) =. O(f)
:= sorry

theorem bigO_strengthen
  : asy_at x₀ => princ f =. o(g) → O(f) =. o(g)
:= sorry

theorem littleO_mul_bigO
  : asy_at x₀ => o(f) * O(g) =. o(f * g)
:= sorry

theorem bigO_mul_littleO
  : asy_at x₀ => O(f) * o(g) =. o(f * g)
:= sorry

theorem bounded_mul_littleO
  : asy_at x₀ => O(1) * o(f) =. o(f)
:= sorry

end Calculus_21.AsymptoticExprRule

local macro "asy_scale_rules" : tactic => `(tactic|
  first
  | apply AsymptoticExprRule.princ_split_add
  | apply AsymptoticExprRule.princ_split_neg
  | apply AsymptoticExprRule.princ_split_sub
  | apply AsymptoticExprRule.princ_split_mul
  | apply AsymptoticExprRule.princ_split_div
  | apply AsymptoticExprRule.littleO_zero
  | apply AsymptoticExprRule.littleO_neg
  | apply AsymptoticExprRule.littleO_smul
  | apply AsymptoticExprRule.littleO_addSelf
  | apply AsymptoticExprRule.littleO_subSelf
  | apply AsymptoticExprRule.littleO_add_littleO
  | apply AsymptoticExprRule.littleO_add!_littleO
  | apply AsymptoticExprRule.littleO_mul_littleO
  | apply AsymptoticExprRule.littleO_npow
  | apply AsymptoticExprRule.princ_mul_littleO
  | apply AsymptoticExprRule.littleO_mul_princ
  | apply AsymptoticExprRule.littleO_div_princ
  | apply AsymptoticExprRule.littleO_transform
  | apply AsymptoticExprRule.littleO_absorbAdd
  | apply AsymptoticExprRule.littleO_absorbAdd'
  | apply AsymptoticExprRule.littleO_transpose
  | apply AsymptoticExprRule.bigO_zero
  | apply AsymptoticExprRule.bigO_self
  | apply AsymptoticExprRule.bigO_neg
  | apply AsymptoticExprRule.bigO_smul
  | apply AsymptoticExprRule.bigO_addSelf
  | apply AsymptoticExprRule.bigO_subSelf
  | apply AsymptoticExprRule.bigO_add_bigO
  | apply AsymptoticExprRule.bigO_add!_bigO
  | apply AsymptoticExprRule.bigO_mul_bigO
  | apply AsymptoticExprRule.bigO_npow
  | apply AsymptoticExprRule.princ_mul_bigO
  | apply AsymptoticExprRule.bigO_mul_princ
  | apply AsymptoticExprRule.bigO_div_princ
  | apply AsymptoticExprRule.bigO_transform
  | apply AsymptoticExprRule.littleO_weaken
  | apply AsymptoticExprRule.bigO_strengthen
  | apply AsymptoticExprRule.littleO_mul_bigO
  | apply AsymptoticExprRule.bigO_mul_littleO
  | apply AsymptoticExprRule.bounded_mul_littleO
)

macro "asy_scale" : tactic => `(tactic|
  first
  | asy_scale_rules
  | gcongr; all_goals asy_scale_rules
  | fail "Failed to scale the asymptotic expression"
)
script_macro asyScale "asy_scale" => `(tactic| asy_scale)

example {f : ℝ → ℝ} :
  asy_at 0 =>
    O(fun x ↦ x) * o(fun x ↦ x ^ 2) + o(fun x ↦ x ^ 3) + f
    =. O(fun x ↦ |x * x ^ 2| + |x ^ 3|) + f
:= by
  asy_at 0
  calc
    _  =. o(fun x ↦ x * x ^ 2) + o(fun x ↦ x ^ 3) + f
          := by asy_scale
    _  =. o(fun x ↦ |x * x ^ 2| + |x ^ 3|) + f
          := by asy_scale
    _  =. O(fun x ↦ |x * x ^ 2| + |x ^ 3|) + f
          := by asy_scale
