/-
    «Calculus_21».Limit.Tactics.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Rules

open Lean.Elab.Tactic (evalTactic)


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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.smul
#guard_msgs (drop info) in
-- #check SeqLimitExprRule.smul'
#guard_msgs (drop info) in
#check FuncLimitExprRule.smul
#guard_msgs (drop info) in
-- #check FuncLimitExprRule.smul'
#guard_msgs (drop info) in
#check LeftLimitExprRule.smul
#guard_msgs (drop info) in
-- #check LeftLimitExprRule.smul'
#guard_msgs (drop info) in
#check RightLimitExprRule.smul
#guard_msgs (drop info) in
-- #check RightLimitExprRule.smul'
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.smul
#guard_msgs (drop info) in
-- #check PosInftyLimitExprRule.smul'
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.smul
#guard_msgs (drop info) in
-- #check NegInftyLimitExprRule.smul'
#guard_msgs (drop info) in
#check InftyLimitExprRule.smul
#guard_msgs (drop info) in
-- #check InftyLimitExprRule.smul'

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.add
#guard_msgs (drop info) in
#check FuncLimitExprRule.add
#guard_msgs (drop info) in
#check LeftLimitExprRule.add
#guard_msgs (drop info) in
#check RightLimitExprRule.add
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.add
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.add
#guard_msgs (drop info) in
#check InftyLimitExprRule.add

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.neg
#guard_msgs (drop info) in
#check FuncLimitExprRule.neg
#guard_msgs (drop info) in
#check LeftLimitExprRule.neg
#guard_msgs (drop info) in
#check RightLimitExprRule.neg
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.neg
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.neg
#guard_msgs (drop info) in
#check InftyLimitExprRule.neg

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.sub
#guard_msgs (drop info) in
#check FuncLimitExprRule.sub
#guard_msgs (drop info) in
#check LeftLimitExprRule.sub
#guard_msgs (drop info) in
#check RightLimitExprRule.sub
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.sub
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.sub
#guard_msgs (drop info) in
#check InftyLimitExprRule.sub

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.mul
#guard_msgs (drop info) in
#check FuncLimitExprRule.mul
#guard_msgs (drop info) in
#check LeftLimitExprRule.mul
#guard_msgs (drop info) in
#check RightLimitExprRule.mul
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.mul
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.mul
#guard_msgs (drop info) in
#check InftyLimitExprRule.mul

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.npow
#guard_msgs (drop info) in
#check FuncLimitExprRule.npow
#guard_msgs (drop info) in
#check LeftLimitExprRule.npow
#guard_msgs (drop info) in
#check RightLimitExprRule.npow
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.npow
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.npow
#guard_msgs (drop info) in
#check InftyLimitExprRule.npow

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.inv
#guard_msgs (drop info) in
#check FuncLimitExprRule.inv
#guard_msgs (drop info) in
#check LeftLimitExprRule.inv
#guard_msgs (drop info) in
#check RightLimitExprRule.inv
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.inv
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.inv
#guard_msgs (drop info) in
#check InftyLimitExprRule.inv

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

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.div
#guard_msgs (drop info) in
#check FuncLimitExprRule.div
#guard_msgs (drop info) in
#check LeftLimitExprRule.div
#guard_msgs (drop info) in
#check RightLimitExprRule.div
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.div
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.div
#guard_msgs (drop info) in
#check InftyLimitExprRule.div
