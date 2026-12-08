/-
    «Calculus_21».Function.CountableZeros.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.Defs

/-! # Zeros within the domain of an `RFunction`

Values of `F.map` outside `F.domain` do not contribute to the zero set.
For a total real map, use `(total f).CountableZeros` to count zeros on all of `ℝ`.
-/

namespace RFunction

/-- The zeros of an `RFunction` within its domain. -/
def zeroSet (F : RFunction) : Set ℝ :=
  {x | x ∈ F.domain ∧ F.map x = 0}

/-- The domain contains at most countably many zeros of the function.
In particular, a zero function with a countable domain satisfies this property. -/
def CountableZeros (F : RFunction) : Prop := F.zeroSet.Countable

@[simp]
theorem mem_zeroSet {F : RFunction} {x : ℝ} :
    x ∈ F.zeroSet ↔ x ∈ F.domain ∧ F.map x = 0 := Iff.rfl

theorem zeroSet_subset_domain (F : RFunction) : F.zeroSet ⊆ F.domain :=
  fun _ hx => hx.1

@[simp]
theorem zeroSet_total (f : ℝ → ℝ) : (total f).zeroSet = {x | f x = 0} := by
  ext x
  simp [zeroSet, total]

/-- Packaging a map as a total function recovers countability on all of `ℝ`. -/
@[simp]
theorem countableZeros_total (f : ℝ → ℝ) :
    (total f).CountableZeros ↔ {x | f x = 0}.Countable := by
  rw [CountableZeros, zeroSet_total]

end RFunction
