/-
    «Calculus_21».Limit.Infinitesimal.Tactics.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.Expr.Rules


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

#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_split_add
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_split_neg
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_split_sub
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_split_mul
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_split_div
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_zero
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_neg
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_smul
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_addSelf
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_subSelf
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_add_littleO
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_add!_littleO
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_mul_littleO
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_npow
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_mul_littleO
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_mul_princ
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_div_princ
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_transform
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_absorbAdd
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_absorbAdd'
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_transpose
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_zero
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_self
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_neg
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_smul
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_addSelf
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_subSelf
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_add_bigO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_add!_bigO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_mul_bigO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_npow
#guard_msgs (drop info) in
#check AsymptoticExprRule.princ_mul_bigO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_mul_princ
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_div_princ
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_transform
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_weaken
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_strengthen
#guard_msgs (drop info) in
#check AsymptoticExprRule.littleO_mul_bigO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bigO_mul_littleO
#guard_msgs (drop info) in
#check AsymptoticExprRule.bounded_mul_littleO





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
