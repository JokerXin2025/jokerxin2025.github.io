/-
    «Calculus_21».Limit.Infinitesimal.Tactics.Rw
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.Tactics.Rules

/-! `asymp_rw [h₁, h₂]` proves a directed congruence goal using the supplied
refinements. Unlike `rw`, it never reverses a refinement or turns it into `=`.
The target specifies the desired expression; unrelated branches close by reflexivity.
-/

macro "asymp_rw" "[" hs:term,* "]" : tactic => `(tactic|
  solve
  | repeat' first
    | assumption
    | first $[| exact $hs]*
    | rfl
    | gcongr)
