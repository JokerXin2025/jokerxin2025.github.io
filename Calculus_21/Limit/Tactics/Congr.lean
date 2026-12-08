/-
    «Calculus_21».Limit.Tactics.Congr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Rules

open Lean.Elab.Tactic (evalTactic)
open Calculus_21


local elab "implement_seq" N:term : tactic => do evalTactic <| ← `(tactic|
  focus
    exists $N
    try intros
)

local elab "implement_func" radius:term : tactic => do evalTactic <| ← `(tactic|
  focus
    refine ⟨$radius, ?radius, ?equal⟩
    case' radius => try auto_side_condition
    case' equal => intros
)

local elab "implement_func'" radius:term : tactic => do evalTactic <| ← `(tactic|
  focus
    refine ⟨$radius, ?radius, ?equal⟩
    case' radius => try auto_side_condition
    case' equal => simp only [and_imp, mem_Ioo, mem_Nbhd]; intros
)

macro "lim_congr" radius:term : tactic => `(tactic| focus
  try gcongr
  try change_to =
  first
  | apply SeqLimitExprRule.ncongr; implement_seq $radius
  | apply FuncLimitExprRule.ncongr; implement_func $radius
  | apply LeftLimitExprRule.ncongr; implement_func $radius
  | apply RightLimitExprRule.ncongr; implement_func $radius
  | apply PosInftyLimitExprRule.ncongr; implement_func $radius
  | apply NegInftyLimitExprRule.ncongr; implement_func $radius
  | apply InftyLimitExprRule.ncongr; implement_func $radius
  | fail "Failed to apply:
  `SeqLimitExprRule.ncongr` ,
  `FuncLimitExprRule.ncongr` ,
  `LeftLimitExprRule.ncongr` ,
  `RightLimitExprRule.ncongr` ,
  `PosInftyLimitExprRule.ncongr` ,
  `NegInftyLimitExprRule.ncongr` ,
  `InftyLimitExprRule.ncongr`"
)

script_macro «lim_congr» "lim_congr" radius:term => `(tactic| lim_congr $radius)
script_info «lim_congr» {
  templates := [{
    lang := zh, tag := "邻域同余性",
    content := ""
  }, {
    lang := en, tag := "Limit Congruence",
    content := ""
  }]
}

macro "lim_congr'" radius:term : tactic => `(tactic| focus
  try gcongr
  try change_to =
  first
  | apply SeqLimitExprRule.ncongr; implement_seq $radius
  | apply FuncLimitExprRule.ncongr; implement_func' $radius
  | apply LeftLimitExprRule.ncongr; implement_func' $radius
  | apply RightLimitExprRule.ncongr; implement_func' $radius
  | apply PosInftyLimitExprRule.ncongr; implement_func' $radius
  | apply NegInftyLimitExprRule.ncongr; implement_func' $radius
  | apply InftyLimitExprRule.ncongr; implement_func' $radius
  | fail "Failed to apply:
  `SeqLimitExprRule.ncongr` ,
  `FuncLimitExprRule.ncongr` ,
  `LeftLimitExprRule.ncongr` ,
  `RightLimitExprRule.ncongr` ,
  `PosInftyLimitExprRule.ncongr` ,
  `NegInftyLimitExprRule.ncongr` ,
  `InftyLimitExprRule.ncongr`"
)

script_macro «lim_congr'» "lim_congr'" radius:term => `(tactic| lim_congr' $radius)
script_info «lim_congr'» {
  templates := [{
    lang := zh, tag := "邻域同余性",
    content := ""
  }, {
    lang := en, tag := "Limit Congruence",
    content := ""
  }]
}

#guard_msgs (drop info) in
#check and_imp
#guard_msgs (drop info) in
#check mem_Ioo
#guard_msgs (drop info) in
#check mem_Nbhd

#guard_msgs (drop info) in
-- #check SeqLimitExprRule.ncongr
#guard_msgs (drop info) in
#check FuncLimitExprRule.ncongr
#guard_msgs (drop info) in
#check LeftLimitExprRule.ncongr
#guard_msgs (drop info) in
#check RightLimitExprRule.ncongr
#guard_msgs (drop info) in
#check PosInftyLimitExprRule.ncongr
#guard_msgs (drop info) in
#check NegInftyLimitExprRule.ncongr
#guard_msgs (drop info) in
#check InftyLimitExprRule.ncongr
