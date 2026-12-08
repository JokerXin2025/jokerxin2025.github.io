/-
    «Calculus_21».Derivative.Tactics.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Rules

open Lean.Elab.Tactic (evalTactic)


local elab "deriv_smul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.smul
  | apply DerivExprRule.smul'
  | apply LeftDerivExprRule.smul
  | apply LeftDerivExprRule.smul'
  | apply RightDerivExprRule.smul
  | apply RightDerivExprRule.smul'
)

macro "deriv_smul" : tactic => `(tactic|
  first
  | deriv_smul_rules
  | gcongr; all_goals deriv_smul_rules
  | fail "Failed to apply:
  `DerivExprRule.smul` , `DerivExprRule.smul'` ,
  `LeftDerivExprRule.smul` , `LeftDerivExprRule.smul'` ,
  `RightDerivExprRule.smul` , `RightDerivExprRule.smul'`"
)

script_macro «deriv_smul» "deriv_smul" => `(tactic| deriv_smul)
script_info «deriv_smul» {
  templates := [{
    lang := zh, tag := "数乘",
    content := ""
  }, {
    lang := en, tag := "Scalar Multiplication",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.smul
#guard_msgs (drop info) in
#check DerivExprRule.smul'
#guard_msgs (drop info) in
#check LeftDerivExprRule.smul
#guard_msgs (drop info) in
#check LeftDerivExprRule.smul'
#guard_msgs (drop info) in
#check RightDerivExprRule.smul
#guard_msgs (drop info) in
#check RightDerivExprRule.smul'
-/

local elab "deriv_add_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.add
  | apply LeftDerivExprRule.add
  | apply RightDerivExprRule.add
)

macro "deriv_add" : tactic => `(tactic|
  first
  | deriv_add_rules
  | gcongr; all_goals deriv_add_rules
  | fail "Failed to apply:
  `DerivExprRule.add` ,
  `LeftDerivExprRule.add` ,
  `RightDerivExprRule.add`"
)

script_macro «deriv_add» "deriv_add" => `(tactic| deriv_add)
script_info «deriv_add» {
  templates := [{
    lang := zh, tag := "加法",
    content := ""
  }, {
    lang := en, tag := "Addition",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.add
#guard_msgs (drop info) in
#check LeftDerivExprRule.add
#guard_msgs (drop info) in
#check RightDerivExprRule.add
-/

local elab "deriv_neg_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.neg
  | apply LeftDerivExprRule.neg
  | apply RightDerivExprRule.neg
)

macro "deriv_neg" : tactic => `(tactic|
  first
  | deriv_neg_rules
  | gcongr; all_goals deriv_neg_rules
  | fail "Failed to apply:
  `DerivExprRule.neg` ,
  `LeftDerivExprRule.neg` ,
  `RightDerivExprRule.neg`"
)

script_macro «deriv_neg» "deriv_neg" => `(tactic| deriv_neg)
script_info «deriv_neg» {
  templates := [{
    lang := zh, tag := "取负",
    content := ""
  }, {
    lang := en, tag := "Negation",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.neg
#guard_msgs (drop info) in
#check LeftDerivExprRule.neg
#guard_msgs (drop info) in
#check RightDerivExprRule.neg
-/

local elab "deriv_sub_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.sub
  | apply LeftDerivExprRule.sub
  | apply RightDerivExprRule.sub
)

macro "deriv_sub" : tactic => `(tactic|
  first
  | deriv_sub_rules
  | gcongr; all_goals deriv_sub_rules
  | fail "Failed to apply:
  `DerivExprRule.sub` ,
  `LeftDerivExprRule.sub` ,
  `RightDerivExprRule.sub`"
)

script_macro «deriv_sub» "deriv_sub" => `(tactic| deriv_sub)
script_info «deriv_sub» {
  templates := [{
    lang := zh, tag := "减法",
    content := ""
  }, {
    lang := en, tag := "Subtraction",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.sub
#guard_msgs (drop info) in
#check LeftDerivExprRule.sub
#guard_msgs (drop info) in
#check RightDerivExprRule.sub
-/

local elab "deriv_mul_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.mul
  | apply LeftDerivExprRule.mul
  | apply RightDerivExprRule.mul
)

macro "deriv_mul" : tactic => `(tactic|
  first
  | deriv_mul_rules
  | gcongr; all_goals deriv_mul_rules
  | fail "Failed to apply:
  `DerivExprRule.mul` ,
  `LeftDerivExprRule.mul` ,
  `RightDerivExprRule.mul`"
)

script_macro «deriv_mul» "deriv_mul" => `(tactic| deriv_mul)
script_info «deriv_mul» {
  templates := [{
    lang := zh, tag := "乘法",
    content := ""
  }, {
    lang := en, tag := "Multiplication",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.mul
#guard_msgs (drop info) in
#check LeftDerivExprRule.mul
#guard_msgs (drop info) in
#check RightDerivExprRule.mul
-/

local elab "deriv_npow_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.npow
  | apply LeftDerivExprRule.npow
  | apply RightDerivExprRule.npow
)

macro "deriv_npow" : tactic => `(tactic|
  first
  | deriv_npow_rules
  | gcongr; all_goals deriv_npow_rules
  | fail "Failed to apply:
  `DerivExprRule.npow` ,
  `LeftDerivExprRule.npow` ,
  `RightDerivExprRule.npow`"
)

script_macro «deriv_npow» "deriv_npow" => `(tactic| deriv_npow)
script_info «deriv_npow» {
  templates := [{
    lang := zh, tag := "自然数幂",
    content := ""
  }, {
    lang := en, tag := "Natural Number Power",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.npow
#guard_msgs (drop info) in
#check LeftDerivExprRule.npow
#guard_msgs (drop info) in
#check RightDerivExprRule.npow
-/

local elab "deriv_inv_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.inv
  | apply LeftDerivExprRule.inv
  | apply RightDerivExprRule.inv
)

macro "deriv_inv" : tactic => `(tactic|
  first
  | deriv_inv_rules
  | gcongr; all_goals deriv_inv_rules
  | fail "Failed to apply:
  `DerivExprRule.inv` ,
  `LeftDerivExprRule.inv` ,
  `RightDerivExprRule.inv`"
)

script_macro «deriv_inv» "deriv_inv" => `(tactic| deriv_inv)
script_info «deriv_inv» {
  templates := [{
    lang := zh, tag := "倒数",
    content := ""
  }, {
    lang := en, tag := "Reciprocal",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.inv
#guard_msgs (drop info) in
#check LeftDerivExprRule.inv
#guard_msgs (drop info) in
#check RightDerivExprRule.inv
-/

local elab "deriv_div_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.div
  | apply LeftDerivExprRule.div
  | apply RightDerivExprRule.div
)

macro "deriv_div" : tactic => `(tactic|
  first
  | deriv_div_rules
  | gcongr; all_goals deriv_div_rules
  | fail "Failed to apply:
  `DerivExprRule.div` ,
  `LeftDerivExprRule.div` ,
  `RightDerivExprRule.div`"
)

script_macro «deriv_div» "deriv_div" => `(tactic| deriv_div)
script_info «deriv_div» {
  templates := [{
    lang := zh, tag := "除法",
    content := ""
  }, {
    lang := en, tag := "Division",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.div
#guard_msgs (drop info) in
#check LeftDerivExprRule.div
#guard_msgs (drop info) in
#check RightDerivExprRule.div
-/

local elab "deriv_comp_rules" : tactic => do evalTactic <| ← `(tactic|
  first
  | apply DerivExprRule.comp
  | apply LeftDerivExprRule.comp
  | apply RightDerivExprRule.comp
)

macro "deriv_comp" : tactic => `(tactic|
  first
  | deriv_comp_rules
  | gcongr; all_goals deriv_comp_rules
  | fail "Failed to apply:
  `DerivExprRule.comp` ,
  `LeftDerivExprRule.comp` ,
  `RightDerivExprRule.comp`"
)

script_macro «deriv_comp» "deriv_comp" => `(tactic| deriv_comp)
script_info «deriv_comp» {
  templates := [{
    lang := zh, tag := "链式法则",
    content := ""
  }, {
    lang := en, tag := "Chain Rule",
    content := ""
  }]
}

/-
#guard_msgs (drop info) in
#check DerivExprRule.comp
#guard_msgs (drop info) in
#check LeftDerivExprRule.comp
#guard_msgs (drop info) in
#check RightDerivExprRule.comp
-/
