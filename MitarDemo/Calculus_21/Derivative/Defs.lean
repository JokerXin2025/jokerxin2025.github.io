/-
    «Calculus_21».Derivative.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Defs.Func


#page sub title "Definitions of Derivative"

section
variable (f : RFunction)

def RFunction.isDerivableAt (x₀ : Df) : Prop :=
  ∃ L : ℝ, Deriv f x₀ L

/-- Two-sided derivability at every point of a set, not a derivative within the set. -/
def RFunction.isDerivableIn (I : Set ℝ) : Prop :=
  ∀ x, ↑x ∈ I → f.isDerivableAt x

def RFunction.isDerivable : Prop :=
  ∀ x, f.isDerivableAt x

def RFunction.isLeftDerivableAt (x₀ : Df) : Prop :=
  ∃ D : ℝ, LeftDeriv f x₀ D

def RFunction.isRightDerivableAt (x₀ : Df) : Prop :=
  ∃ D : ℝ, RightDeriv f x₀ D

open Classical in
/-- Derivative Operator -/
noncomputable def Diff : RFunction {x | ∃ hx : x ∈ Df, f.isDerivableAt ⟨x, hx⟩} :=
  fun x => choose x.property.choose_spec

open Classical in
lemma RFunction.isDerivableAt.toDeriv {x₀ : Df}
  : (h : f.isDerivableAt x₀) → Deriv f x₀ (Diff f ⟨x₀, ⟨x₀.property, h⟩⟩)
:= choose_spec

theorem Deriv.toLeft {f : RFunction Df} {x₀ : Df} {D : ℝ}
  : Deriv f x₀ D → LeftDeriv f x₀ D
:= by sorry

theorem Deriv.toRight {f : RFunction Df} {x₀ : Df} {D : ℝ}
  : Deriv f x₀ D → RightDeriv f x₀ D
:= by sorry

end
