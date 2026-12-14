/-
    «Calculus_21».Derivative.HigherOrder
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs


namespace Calculus_21

noncomputable def RFunction.nthDiff (n : ℕ) (f : RFunction) : RFunction :=
  match n with
  | 0     => f
  | n + 1 => (f.nthDiff n).diff

notation "D[" n "]" => RFunction.nthDiff n

namespace RFunction
variable (n : ℕ) (f : RFunction) (x₀ : ℝ) (S : Set ℝ)

def isNthDerivableAt : Prop :=
  match D[n] f x₀ with
  | .val _  => True
  | _       => False

def isNthDerivableIn : Prop :=
  ∀ x ∈ S, f.isNthDerivableAt n x

def isNthDerivable : Prop :=
  ∀ x ∈ f.domain, f.isNthDerivableAt n x

end RFunction


namespace NthDiffRule
variable {f g : RFunction} {n : ℕ} {x₀ : ℝ}

protected lemma zero
  : D[0] λx.f = λx.f
:= rfl

protected lemma succ
  : D[n+1] λx.f = (D[n] λx.f).diff
:= rfl

protected theorem smul {k : ℝ}
  : D[n] (fun x ↦ ↑'k * f x) = ↑'k • D[n] λx.f
:= sorry

protected theorem add
  : D[n] (fun x ↦ f x + g x) =. D[n] λx.f + D[n] λx.g
:= sorry

protected theorem neg
  : D[n] (fun x ↦ - f x) = - D[n] λx.f
:= sorry

protected theorem sub
  : D[n] (fun x ↦ f x - g x) =. D[n] λx.f - D[n] λx.g
:= sorry

protected theorem affine {k b : ℝ}
  : D[n] (rfun x ↦ ⇧f (↑k * x + ↑b)) =. ↑'k ^ ↑ₙ'n • (rfun x ↦ ⇧(D[n] f) (↑k * x + ↑b))
:= sorry

end NthDiffRule

end Calculus_21
