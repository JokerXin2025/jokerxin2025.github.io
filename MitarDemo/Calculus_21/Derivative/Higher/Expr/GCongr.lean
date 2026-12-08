/-
    «Calculus_21».Derivative.Higher.Expr.GCongr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Algebra


open NthDerivValue
variable {A A' B B' : NthDerivValue} {k k' : ℝ}

@[gcongr]
private theorem add_congr
  : A =. A' → B =. B' → A + B =. A' + B'
:= by
  intro hA hB
  rcases polyEq_iff.mp hA with hA | hA
  · rcases polyEq_iff.mp hB with hB | hB
    · subst_vars; rfl
    · subst B'; rw [add_unknown]; exact polyEq_unknown
  · subst A'; rw [unknown_add]; exact polyEq_unknown

@[gcongr]
private theorem neg_congr
  : A =. A' → -A =. -A'
:= by
  intro h
  rcases polyEq_iff.mp h with h | h
  · subst_vars; rfl
  · subst A'; rw [unknown_neg]; exact polyEq_unknown

@[gcongr]
private theorem sub_congr
  : A =. A' → B =. B' → A - B =. A' - B'
:= fun hA hB => add_congr hA (neg_congr hB)

@[gcongr]
private theorem mul_congr
  : A =. A' → B =. B' → A * B =. A' * B'
:= by
  intro hA hB
  rcases polyEq_iff.mp hA with hA | hA
  · rcases polyEq_iff.mp hB with hB | hB
    · subst_vars; rfl
    · subst B'; rw [mul_unknown]; exact polyEq_unknown
  · subst A'; rw [unknown_mul]; exact polyEq_unknown

@[gcongr]
private theorem smul_congr
  : k = k' → A =. A' → k • A =. k' • A'
:= by
  intro hk hA
  subst k'
  rcases polyEq_iff.mp hA with hA | hA
  · subst_vars; rfl
  · subst A'; rw [smul_unknown]; exact polyEq_unknown
