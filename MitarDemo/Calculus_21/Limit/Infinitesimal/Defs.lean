/-
    «Calculus_21».Limit.Infinitesimal.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Defs


/-! # Definitions of Infinitesimal -/

namespace RFunction
variable {Df : RSet} (f : RFunction Df) (x₀ : ℝ)

/-- Infinitesimal -/
abbrev isInfinitesimal : Prop :=
  FuncLimit f x₀ 0

/-- Left Infinitesimal -/
abbrev isLeftInfinitesimal : Prop :=
  LeftLimit f x₀ 0

/-- Right Infinitesimal -/
abbrev isRightInfinitesimal : Prop :=
  RightLimit f x₀ 0

end RFunction


/-! # Properties of Infinitesimal -/

namespace RFunction
variable {Df Dg : RSet} {f : RFunction Df} {g : RFunction Dg} {x₀ δ : ℝ}

/-- Bounded RFunction × Infinitesimal -/
theorem Infinitesimal.mulBounded
    (h_bound : f.isBounded)
    (h_ifs : g.isInfinitesimal x₀)
    (h_f_dom : ∃ δ > 0, Nbhd x₀ δ ⊆ Df)
  : (f *ᵈ g).isInfinitesimal x₀
:= sorry

/-- Locally Bounded RFunction × Infinitesimal -/
theorem Infinitesimal.mulLocalBounded
    (h_bound : f.isLocallyBounded x₀)
    (h_ifs : g.isInfinitesimal x₀)
    (h_f_dom : ∃ δ > 0, Nbhd x₀ δ ⊆ Df)
  : (f *ᵈ g).isInfinitesimal x₀
:= sorry

/-- Infinitesimal + Infinitesimal -/
theorem Infinitesimal.add
    (h_f : f.isInfinitesimal x₀)
    (h_g : g.isInfinitesimal x₀)
  : (f +ᵈ g).isInfinitesimal x₀
:= sorry

/-- Infinitesimal × Infinitesimal -/
theorem Infinitesimal.mul
    (h_f : f.isInfinitesimal x₀)
    (h_g : g.isInfinitesimal x₀)
  : (f *ᵈ g).isInfinitesimal x₀
:= sorry

end RFunction
