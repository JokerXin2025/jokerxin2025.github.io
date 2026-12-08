/-
    «Calculus_21».Sequence.Concepts
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Sequence.Defs


#page sub title (label := "RSequenceBoundedness")
"Boundedness of Real-valued Sequence"

namespace RSequence
variable {Da : Set ℕ} (a : RSequence Da)

/-- The real-valued sequence `a` is bounded. -/
def isBounded : Prop :=
  ∃ M > 0, ∀ n, |a n| < M

/-- The real-valued sequence `a` is upper-bounded. -/
def isUpperBounded : Prop :=
  ∃ M > 0, ∀ n, a n < M

/-- The real-valued sequence `a` is lower-bounded. -/
def isLowerBounded : Prop :=
  ∃ M > 0, ∀ n, a n > -M

end RSequence
