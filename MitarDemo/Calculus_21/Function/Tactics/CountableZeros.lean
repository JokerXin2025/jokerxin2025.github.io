/-
    «Calculus_21».Function.Tactics.CountableZeros
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.Tactics.CountableZeros.Total

/-! # Countable zero set inference

`countable_zeros` proves `F.CountableZeros`, counting zeros only in `F.domain`.
For a real map on all of `ℝ`, state the goal as `(total f).CountableZeros`.
Extend the tactic with rules in the `AutoCountableZeros` Aesop rule set.
-/

/-- Infer countable zeros, backtracking over sufficient conditions. -/
macro "countable_zeros" : tactic => `(tactic|
  aesop (rule_sets := [AutoCountableZeros])
    (config := { useSimpAll := false, useDefaultSimpSet := false, terminal := true }))

script_macro countableZeros "countable_zeros" => `(tactic| countable_zeros)
