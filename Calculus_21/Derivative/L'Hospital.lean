/-
    «Calculus_21».Derivative.L'Hospital
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs
-- import «Calculus_21».Derivative.MeanValue


namespace Calculus_21

section
variable {f g : RFunction} {𝕒 : LimitPosition}

#page theorem lhopital_zero_finite {L : ℝ}
    (h_f : lim 𝕒 λx.f = the 0)
    (h_g : lim 𝕒 λx.g = the 0)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = the L)
  : lim 𝕒 (fun x ↦ f x / g x) = the L
:= sorry

#page theorem lhopital_zero_posInfty
    (h_f : lim 𝕒 λx.f = the 0)
    (h_g : lim 𝕒 λx.g = the 0)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = pos_infty)
  : lim 𝕒 (fun x ↦ f x / g x) = pos_infty
:= sorry

theorem lhopital_zero_negInfty
    (h_f : lim 𝕒 λx.f = the 0)
    (h_g : lim 𝕒 λx.g = the 0)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = neg_infty)
  : lim 𝕒 (fun x ↦ f x / g x) = neg_infty
:= sorry

theorem lhopital_zero_unsignedInfty
    (h_f : lim 𝕒 λx.f = the 0)
    (h_g : lim 𝕒 λx.g = the 0)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) =. infty)
  : lim 𝕒 (fun x ↦ f x / g x) =. infty
:= sorry

#page theorem lhopital_infty_finite {L : ℝ}
    (h_g : lim 𝕒 λx.g =. infty)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = the L)
  : lim 𝕒 (fun x ↦ f x / g x) = the L
:= sorry

#page theorem lhopital_infty_posInfty
    (h_g : lim 𝕒 λx.g =. infty)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = pos_infty)
  : lim 𝕒 (fun x ↦ f x / g x) = pos_infty
:= sorry

theorem lhopital_infty_negInfty
    (h_g : lim 𝕒 λx.g =. infty)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) = neg_infty)
  : lim 𝕒 (fun x ↦ f x / g x) = neg_infty
:= sorry

theorem lhopital_infty_unsignedInfty
    (h_g : lim 𝕒 λx.g =. infty)
    (h_deriv : lim 𝕒 (fun x ↦ f.diff x / g.diff x) =. infty)
  : lim 𝕒 (fun x ↦ f x / g x) =. infty
:= sorry

end

/-- **Single Application of L'Hôpital's Rules**

    __Usage__ `lim_luo`

    - `lim_luo` tries to apply L'Hospital's rule once to the limit expression.

    __Examples__
    ```lean
    ```
-/
macro "lim_luo" : tactic => `(tactic| focus
  first
  | apply L'Hospital_x₀_zero
  all_goals /- try lim_cont -/ skip
)

end Calculus_21
