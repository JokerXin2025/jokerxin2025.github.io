/-
    «Calculus_21».Integral.Net.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Function.Defs


class NetDomain (Index : Type) where
  nonempty : Nonempty Index
  rel : Index → Index → Prop
  refl : ∀ i, rel i i
  trans : ∀ i j k, rel i j → rel j k → rel i k
  upper : ∀ i j, ∃ k, rel i k ∧ rel j k

infix:50 " ≼ " => NetDomain.rel

section
variable {Index : Type} [NetDomain Index]

def NetLimit (A : Index → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ i₀, ∀ i, i₀ ≼ i → |A i - L| < ε

def NetConverges (A : Index → ℝ) : Prop :=
  ∃ L, NetLimit A L

end


/-! # Elementary Limit Laws -/

namespace NetLimit
variable {Index : Type} [h_net : NetDomain Index] {A B : Index → ℝ} {C k L₁ L₂ : ℝ}

theorem unique
  : NetLimit A L₁ → NetLimit A L₂ → L₁ = L₂
:= by
  intro h₁ h₂
  by_contra h_ne
  have h_pos : 0 < |L₁ - L₂| := abs_pos.mpr (sub_ne_zero.mpr h_ne)
  obtain ⟨i, hi⟩ := h₁ (|L₁ - L₂| / 3) (by positivity)
  obtain ⟨j, hj⟩ := h₂ (|L₁ - L₂| / 3) (by positivity)
  obtain ⟨k, hik, hjk⟩ := h_net.upper i j
  have h₁k := (abs_lt.mp (hi k hik))
  have h₂k := (abs_lt.mp (hj k hjk))
  rcases le_total L₁ L₂ with h_le | h_le
  · rw [abs_of_nonpos (sub_nonpos.mpr h_le)] at *
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h_le)] at *
    linarith

theorem const
  : NetLimit (fun _ : Index ↦ C) C
:= by
  intro ε h_ε
  obtain ⟨i⟩ := h_net.nonempty
  exact ⟨i, fun _ _ => by simpa using h_ε⟩

theorem congr
    (h_lim : NetLimit A L₁)
    (h_eq : ∃ i₀, ∀ i, i₀ ≼ i → A i = B i)
  : NetLimit B L₁
:= by
  intro ε h_ε
  obtain ⟨i, hi⟩ := h_lim ε h_ε
  obtain ⟨j, hj⟩ := h_eq
  obtain ⟨k, hik, hjk⟩ := h_net.upper i j
  refine ⟨k, fun l hkl => ?_⟩
  rw [← hj l (h_net.trans j k l hjk hkl)]
  exact hi l (h_net.trans i k l hik hkl)

theorem smul
  : NetLimit A L₁ → NetLimit (C • A) (C * L₁)
:= sorry

theorem add
  : NetLimit A L₁ → NetLimit B L₂ → NetLimit (A + B) (L₁ + L₂)
:= sorry

theorem neg
  : NetLimit A L₁ → NetLimit (-A) (-L₁)
:= sorry

theorem sub
  : NetLimit A L₁ → NetLimit B L₂ → NetLimit (A - B) (L₁ - L₂)
:= sorry

theorem preservesNonneg
    (h_lim : NetLimit A L₁)
    (h_nonneg : ∃ i₀, ∀ i, i₀ ≼ i → 0 ≤ A i)
  : L₁ ≥ 0
:= sorry

theorem eventuallyBounded
    (h_lim : NetLimit A L₁)
  : ∃ M > 0, ∃ i₀, ∀ i, i₀ ≼ i → |A i| < M
:= sorry

end NetLimit
