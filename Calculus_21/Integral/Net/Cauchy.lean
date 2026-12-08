/-
    «Calculus_21».Integral.Net.Cauchy
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Net.Defs

section
variable {Index : Type} [NetDomain Index] {A : Index → ℝ}

def NetCauchy (A : Index → ℝ) : Prop :=
  ∀ ε > 0, ∃ i₀, ∀ i₁ i₂, i₀ ≼ i₁ → i₀ ≼ i₂ → |A i₁ - A i₂| < ε

theorem NetLimit.cauchy {L₁ : ℝ}
  : NetLimit A L₁ → NetCauchy A
:= by
  intro h_lim ε h_ε
  obtain ⟨i, hi⟩ := h_lim (ε / 2) (by positivity)
  refine ⟨i, fun j k hij hik => ?_⟩
  have hj := abs_lt.mp (hi j hij)
  have hk := abs_lt.mp (hi k hik)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Completeness follows from the supremum of eventual lower bounds -/
theorem NetCauchy.converges
  : NetCauchy A → NetConverges A
:= by
  intro h_cauchy
  let S : Set ℝ := {x | ∃ i, ∀ j, i ≼ j → x ≤ A j}
  obtain ⟨i₀, hi₀⟩ := h_cauchy 1 zero_lt_one
  have hS_nonempty : S.Nonempty := by
    refine ⟨A i₀ - 1, i₀, fun j hij => ?_⟩
    have h := abs_lt.mp (hi₀ j i₀ hij (NetDomain.refl i₀))
    linarith
  have hS_bdd : BddAbove S := by
    refine ⟨A i₀ + 1, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hij, hi₀j⟩ := NetDomain.upper i i₀
    have h_lower := hi j hij
    have h_upper := abs_lt.mp (hi₀ j i₀ hi₀j (NetDomain.refl i₀))
    linarith
  refine ⟨sSup S, ?_⟩
  intro ε h_ε
  obtain ⟨i, hi⟩ := h_cauchy (ε / 2) (by positivity)
  refine ⟨i, fun j hij => ?_⟩
  have h_lower : A j - ε / 2 ≤ sSup S := by
    apply le_csSup hS_bdd
    refine ⟨i, fun k hik => ?_⟩
    have h := abs_lt.mp (hi j k hij hik)
    linarith
  have h_upper : sSup S ≤ A j + ε / 2 := by
    apply csSup_le hS_nonempty
    intro x hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hil, hkl⟩ := NetDomain.upper i k
    have h_bound := hk l hkl
    have h_near := abs_lt.mp (hi l j hil hij)
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem NetCauchy_iff_NetConverges
  : NetCauchy A ↔ NetConverges A
:= by
  constructor
  · exact NetCauchy.converges
  · rintro ⟨L, hL⟩
    exact hL.cauchy

end
