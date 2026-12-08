/-
    «Calculus_21».Limit.Infinitesimal.BigO
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.LittleO


def BigOAt (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ C > 0, EventuallyAt a (fun x => |f x| ≤ C * |g x|)

def EventuallyBoundedAt (a : ℝ) (f : ℝ → ℝ) : Prop :=
  BigOAt a f 1

namespace BigOAt
variable {a : ℝ} {f g : ℝ → ℝ}

theorem iff_div_eventuallyBounded (hg : EventuallyNonzeroAt a g) :
    BigOAt a f g ↔ EventuallyBoundedAt a (f / g) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, (h.and hg).mono fun x hx => ?_⟩
    have hg' : 0 < |g x| := abs_pos.mpr hx.2
    have he : |f x / g x| ≤ C := by
      rw [abs_div]
      exact (div_le_iff₀ hg').mpr hx.1
    simpa only [Pi.div_apply, Pi.one_apply, abs_one, mul_one] using he
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, (h.and hg).mono fun x hx => ?_⟩
    have hg' : 0 < |g x| := abs_pos.mpr hx.2
    have he : |f x / g x| ≤ C := by
      simpa only [Pi.div_apply, Pi.one_apply, abs_one, mul_one] using hx.1
    rw [abs_div] at he
    exact (div_le_iff₀ hg').mp he

end BigOAt
