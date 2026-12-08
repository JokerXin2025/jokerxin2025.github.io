/-
    «Calculus_21».Function.CountableZeros.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros.Defs

/-! # Basic rules for domain-relative countable zero sets -/

namespace RFunction

/-- Restricting the domain and preserving the map there can only remove zeros. -/
theorem zeroSet_mono {F G : RFunction} (h_dom : F.domain ⊆ G.domain)
    (h_map : Set.EqOn F.map G.map F.domain) : F.zeroSet ⊆ G.zeroSet := by
  intro x hx
  exact ⟨h_dom hx.1, (h_map hx.1).symm.trans hx.2⟩

/-- Only the map on the common domain determines the zero set. -/
theorem zeroSet_congr {F G : RFunction} (h_dom : F.domain = G.domain)
    (h_map : Set.EqOn F.map G.map F.domain) : F.zeroSet = G.zeroSet := by
  ext x
  constructor
  · intro hx
    exact ⟨h_dom ▸ hx.1, (h_map hx.1).symm.trans hx.2⟩
  · intro hx
    have hx_dom : x ∈ F.domain := h_dom.symm ▸ hx.1
    exact ⟨hx_dom, (h_map hx_dom).trans hx.2⟩

namespace CountableZeros

/-- A function which is nonzero throughout its domain has a countable zero set. -/
theorem of_ne {F : RFunction} (h : ∀ x ∈ F.domain, F.map x ≠ 0) :
    F.CountableZeros := by
  have h_zero : F.zeroSet = ∅ := by
    ext x
    simp only [mem_zeroSet, Set.mem_empty_iff_false, iff_false]
    exact fun hx => h x hx.1 hx.2
  change F.zeroSet.Countable
  rw [h_zero]
  exact Set.countable_empty

theorem of_countable_domain {F : RFunction} (h : F.domain.Countable) :
    F.CountableZeros :=
  h.mono F.zeroSet_subset_domain

/-- Injectivity is only required on the domain, not on the total map. -/
theorem of_injOn {F : RFunction} (h : Set.InjOn F.map F.domain) :
    F.CountableZeros := by
  have h_maps : Set.MapsTo F.map F.zeroSet ({0} : Set ℝ) := by
    intro x hx
    exact Set.mem_singleton_iff.mpr hx.2
  exact h_maps.countable_of_injOn (h.mono F.zeroSet_subset_domain)
    (Set.countable_singleton 0)

theorem of_injective {F : RFunction} (h : Function.Injective F.map) :
    F.CountableZeros :=
  of_injOn h.injOn

/-- Countable zeros are preserved by restricting the domain and keeping the
same values on the smaller domain. Enlarging the domain need not preserve them. -/
theorem mono {F G : RFunction} (h : F.CountableZeros)
    (h_dom : G.domain ⊆ F.domain) (h_map : Set.EqOn G.map F.map G.domain) :
    G.CountableZeros :=
  Set.Countable.mono (zeroSet_mono h_dom h_map) h

theorem congr {F G : RFunction} (h : F.CountableZeros)
    (h_dom : F.domain = G.domain) (h_map : Set.EqOn F.map G.map F.domain) :
    G.CountableZeros := by
  change G.zeroSet.Countable
  rw [← zeroSet_congr h_dom h_map]
  exact h

end CountableZeros

theorem countableZeros_congr {F G : RFunction} (h_dom : F.domain = G.domain)
    (h_map : Set.EqOn F.map G.map F.domain) :
    F.CountableZeros ↔ G.CountableZeros := by
  simp only [CountableZeros, zeroSet_congr h_dom h_map]

/-! # Zero sets of operations -/

@[simp]
theorem zeroSet_neg (F : RFunction) : (-F).zeroSet = F.zeroSet := by
  ext x
  change (x ∈ F.domain ∧ -F.map x = 0) ↔ x ∈ F.domain ∧ F.map x = 0
  simp only [neg_eq_zero]

theorem zeroSet_mul (F G : RFunction) :
    (F * G).zeroSet = (F.zeroSet ∩ G.domain) ∪ (G.zeroSet ∩ F.domain) := by
  ext x
  change ((x ∈ F.domain ∧ x ∈ G.domain) ∧ F.map x * G.map x = 0) ↔
    ((x ∈ F.domain ∧ F.map x = 0) ∧ x ∈ G.domain) ∨
      ((x ∈ G.domain ∧ G.map x = 0) ∧ x ∈ F.domain)
  rw [mul_eq_zero]
  aesop

/-- Denominator zeros are excluded by the quotient's domain. -/
theorem zeroSet_div (F G : RFunction) :
    (F / G).zeroSet = F.zeroSet ∩ G.domain ∩ {x | G.map x ≠ 0} := by
  ext x
  change (((x ∈ F.domain ∧ x ∈ G.domain) ∧ G.map x ≠ 0) ∧
    F.map x / G.map x = 0) ↔
      ((x ∈ F.domain ∧ F.map x = 0) ∧ x ∈ G.domain) ∧ G.map x ≠ 0
  rw [div_eq_zero_iff]
  aesop

/-- An inverse has no zeros within its domain, regardless of the original map. -/
@[simp]
theorem zeroSet_inv (F : RFunction) : F⁻¹.zeroSet = ∅ := by
  ext x
  change ((x ∈ F.domain ∧ F.map x ≠ 0) ∧ (F.map x)⁻¹ = 0) ↔ False
  simp only [inv_eq_zero]
  aesop

@[simp]
theorem zeroSet_smul {k : ℝ} (hk : k ≠ 0) (F : RFunction) :
    (k • F).zeroSet = F.zeroSet := by
  ext x
  change (x ∈ F.domain ∧ k * F.map x = 0) ↔ x ∈ F.domain ∧ F.map x = 0
  simp only [mul_eq_zero, hk, false_or]

@[simp]
theorem zeroSet_zero_smul (F : RFunction) : ((0 : ℝ) • F).zeroSet = F.domain := by
  ext x
  change (x ∈ F.domain ∧ (0 : ℝ) * F.map x = 0) ↔ x ∈ F.domain
  simp only [zero_mul, and_true]

@[simp]
theorem zeroSet_natPow {n : ℕ} (hn : n ≠ 0) (F : RFunction) :
    (F ^ n).zeroSet = F.zeroSet := by
  ext x
  change (x ∈ F.domain ∧ F.map x ^ n = 0) ↔ x ∈ F.domain ∧ F.map x = 0
  simp only [pow_eq_zero_iff hn]

@[simp]
theorem zeroSet_natPow_zero (F : RFunction) : (F ^ (0 : ℕ)).zeroSet = ∅ := by
  ext x
  change (x ∈ F.domain ∧ F.map x ^ (0 : ℕ) = 0) ↔ False
  simp only [pow_zero, one_ne_zero, and_false]

/-- Function-valued real powers require a positive base on their domain. -/
@[simp]
theorem zeroSet_rpow (F G : RFunction) : (F ^ G).zeroSet = ∅ := by
  ext x
  change (((x ∈ F.domain ∧ x ∈ G.domain) ∧ 0 < F.map x) ∧
    F.map x ^ G.map x = 0) ↔ False
  constructor
  · intro hx
    exact (Real.rpow_pos_of_pos hx.1.2 _).ne' hx.2
  · exact False.elim

namespace CountableZeros

theorem neg {F : RFunction} (h : F.CountableZeros) : (-F).CountableZeros := by
  simpa only [CountableZeros, zeroSet_neg] using h

theorem mul {F G : RFunction} (hF : F.CountableZeros) (hG : G.CountableZeros) :
    (F * G).CountableZeros := by
  change (F * G).zeroSet.Countable
  apply Set.Countable.mono ?_ (Set.Countable.union hF hG)
  intro x hx
  change (x ∈ F.domain ∧ x ∈ G.domain) ∧ F.map x * G.map x = 0 at hx
  rcases mul_eq_zero.mp hx.2 with h_zero | h_zero
  · exact Or.inl ⟨hx.1.1, h_zero⟩
  · exact Or.inr ⟨hx.1.2, h_zero⟩

/-- No countability hypothesis on the denominator is needed. -/
theorem div {F G : RFunction} (h : F.CountableZeros) : (F / G).CountableZeros := by
  change (F / G).zeroSet.Countable
  rw [zeroSet_div]
  exact Set.Countable.mono (fun _ hx => hx.1.1) h

theorem inv (F : RFunction) : F⁻¹.CountableZeros := by
  simp only [CountableZeros, zeroSet_inv, Set.countable_empty]

theorem smul {F : RFunction} {k : ℝ} (h : F.CountableZeros) (hk : k ≠ 0) :
    (k • F).CountableZeros := by
  simpa only [CountableZeros, zeroSet_smul hk] using h

theorem natPow_zero (F : RFunction) : (F ^ (0 : ℕ)).CountableZeros := by
  simp only [CountableZeros, zeroSet_natPow_zero, Set.countable_empty]

theorem natPow {F : RFunction} (h : F.CountableZeros) (n : ℕ) :
    (F ^ n).CountableZeros := by
  by_cases hn : n = 0
  · subst n
    exact natPow_zero F
  · simpa only [CountableZeros, zeroSet_natPow hn] using h

theorem rpow (F G : RFunction) : (F ^ G).CountableZeros := by
  simp only [CountableZeros, zeroSet_rpow, Set.countable_empty]

end CountableZeros

end RFunction
