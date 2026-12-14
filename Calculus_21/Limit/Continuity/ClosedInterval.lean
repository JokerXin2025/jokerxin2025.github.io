/-
    «Calculus_21».Limit.Continuity.ClosedInterval
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Continuity.Defs


namespace Calculus_21

variable {f : RFunction} {l r : ℝ}

#page theorem min_existence
    (h_l_lt_r : l < r)
    (h_cont : f.isContinuousOnIcc l r)
  : ∃ m ∈ Icc l r, f.isMinimumPointOn (Icc l r) m
:= sorry

#page theorem max_existence
    (h_l_lt_r : l < r)
    (h_cont : f.isContinuousOnIcc l r)
  : ∃ m ∈ Icc l r, f.isMaximumPointOn (Icc l r) m
:= sorry

#page theorem interm_existence {C : ℝ}
    (h_lr : l < r)
    (h_interm : f l < C ∧ C < f r)
    (h_cont : f.isContinuousOnIcc l r)
  : ∃ c ∈ Ioo l r, f c = C
:= sorry

theorem interm_existence' {C : ℝ}
    (h_lr : l < r)
    (h_interm : f r < C ∧ C < f l)
    (h_cont : f.isContinuousOnIcc l r)
  : ∃ c ∈ Ioo l r, f c = C
:= sorry

end Calculus_21
