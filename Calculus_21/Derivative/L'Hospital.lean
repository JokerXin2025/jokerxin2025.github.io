/-
    «Calculus_21».Derivative.L'Hospital
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs
-- import «Calculus_21».Derivative.MeanValue


namespace Calculus_21

section
variable {f g : RFunction} {x₀ L : ℝ}

#page theorem lhopital_zero_finite
    (h_f : lim x₀ λ.f = the 0)
    (h_g : lim x₀ λ.g = the 0)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = the L)
  : lim x₀ (fun x ↦ f x / g x) = the L
:= sorry

#page theorem lhopital_zero_posInfty
    (h_f : lim x₀ λ.f = the 0)
    (h_g : lim x₀ λ.g = the 0)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = +∞)
  : lim x₀ (fun x ↦ f x / g x) = +∞
:= sorry

theorem lhopital_zero_negInfty
    (h_f : lim x₀ λ.f = the 0)
    (h_g : lim x₀ λ.g = the 0)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = -∞)
  : lim x₀ (fun x ↦ f x / g x) = -∞
:= sorry

theorem lhopital_zero_unsignedInfty
    (h_f : lim x₀ λ.f = the 0)
    (h_g : lim x₀ λ.g = the 0)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = ∞)
  : lim x₀ (fun x ↦ f x / g x) = ∞
:= sorry

#page theorem lhopital_infty_finite
    (h_g : lim x₀ λ.g =. ∞)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = the L)
  : lim x₀ (fun x ↦ f x / g x) = the L
:= sorry

#page theorem lhopital_infty_posInfty
    (h_g : lim x₀ λ.g =. ∞)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = +∞)
  : lim x₀ (fun x ↦ f x / g x) = +∞
:= sorry

theorem lhopital_infty_negInfty
    (h_g : lim x₀ λ.g =. ∞)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = -∞)
  : lim x₀ (fun x ↦ f x / g x) = -∞
:= sorry

theorem lhopital_infty_unsignedInfty
    (h_g : lim x₀ λ.g =. ∞)
    (h_deriv : lim x₀ (fun x ↦ f.diff x / g.diff x) = ∞)
  : lim x₀ (fun x ↦ f x / g x) = ∞
:= sorry

end

end Calculus_21
