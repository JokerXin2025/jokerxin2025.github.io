/-
    «Calculus_21».Function.CountableZeros.Composition
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros.Rules

/-! # Countable zeros of compositions

Composition takes the preimage of the outer function's zero set, restricted to
the inner function's domain. Only fibers above actual outer zeros need to be
countable; countability of the inner function's own zero set is not sufficient.
-/

namespace RFunction

/-- The points in the function's domain which map to `y`. -/
def fiber (F : RFunction) (y : ℝ) : Set ℝ :=
  {x | x ∈ F.domain ∧ F.map x = y}

@[simp]
theorem mem_fiber {F : RFunction} {x y : ℝ} :
    x ∈ F.fiber y ↔ x ∈ F.domain ∧ F.map x = y := Iff.rfl

theorem fiber_subset_domain (F : RFunction) (y : ℝ) : F.fiber y ⊆ F.domain :=
  fun _ hx => hx.1

@[simp]
theorem fiber_zero (F : RFunction) : F.fiber 0 = F.zeroSet := rfl

/-- A fiber can also be expressed as the zeros of a translated function.
This bridge is not a simp rule, so both useful forms remain available. -/
theorem fiber_eq_zeroSet_sub_constant (F : RFunction) (y : ℝ) :
    F.fiber y = (F - Const y).zeroSet := by
  ext x
  change (x ∈ F.domain ∧ F.map x = y) ↔
    ((x ∈ F.domain ∧ x ∈ Iii) ∧ F.map x - y = 0)
  simp only [Iii, Set.mem_univ, and_true, sub_eq_zero]

theorem countable_fiber_of_injOn {F : RFunction}
    (h : Set.InjOn F.map F.domain) (y : ℝ) : (F.fiber y).Countable := by
  have h_maps : Set.MapsTo F.map (F.fiber y) ({y} : Set ℝ) := by
    intro x hx
    exact Set.mem_singleton_iff.mpr hx.2
  exact h_maps.countable_of_injOn (h.mono (F.fiber_subset_domain y))
    (Set.countable_singleton y)

theorem zeroSet_comp (F G : RFunction) :
    (F ⊙ G).zeroSet = G.domain ∩ G.map ⁻¹' F.zeroSet := by
  ext x
  change ((x ∈ G.domain ∧ G.map x ∈ F.domain) ∧ F.map (G.map x) = 0) ↔
    x ∈ G.domain ∧ G.map x ∈ F.domain ∧ F.map (G.map x) = 0
  exact and_assoc

theorem zeroSet_comp_eq_biUnion (F G : RFunction) :
    (F ⊙ G).zeroSet = ⋃ y ∈ F.zeroSet, G.fiber y := by
  ext x
  simp only [zeroSet_comp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
    mem_fiber]
  constructor
  · intro hx
    exact ⟨G.map x, hx.2, hx.1, rfl⟩
  · rintro ⟨y, hy, hx_dom, hxy⟩
    exact ⟨hx_dom, hxy.symm ▸ hy⟩

/-- Fibers over outer zeros are subsets of the composite's zero set. -/
theorem fiber_subset_zeroSet_comp {F G : RFunction} {y : ℝ} (hy : y ∈ F.zeroSet) :
    G.fiber y ⊆ (F ⊙ G).zeroSet := by
  intro x hx
  rw [zeroSet_comp]
  change x ∈ G.domain ∧ G.map x ∈ F.zeroSet
  exact ⟨hx.1, hx.2.symm ▸ hy⟩

theorem zeroSet_comp_of_empty {F : RFunction} (h : F.zeroSet = ∅) (G : RFunction) :
    (F ⊙ G).zeroSet = ∅ := by
  rw [zeroSet_comp, h]
  simp only [Set.preimage_empty, Set.inter_empty]

theorem zeroSet_comp_of_singleton {F : RFunction} {y : ℝ}
    (h : F.zeroSet = {y}) (G : RFunction) : (F ⊙ G).zeroSet = G.fiber y := by
  ext x
  simp only [zeroSet_comp, h, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, mem_fiber]

/-- When the outer zero set is countable, countability of the relevant fibers
is both necessary and sufficient for the composite to have countable zeros. -/
theorem countableZeros_comp_iff {F G : RFunction} (h : F.CountableZeros) :
    (F ⊙ G).CountableZeros ↔ ∀ y ∈ F.zeroSet, (G.fiber y).Countable := by
  change (F ⊙ G).zeroSet.Countable ↔ _
  rw [zeroSet_comp_eq_biUnion]
  exact Set.Countable.biUnion_iff h

namespace CountableZeros

theorem comp_of_countable_fibers {F G : RFunction} (hF : F.CountableZeros)
    (hG : ∀ y ∈ F.zeroSet, (G.fiber y).Countable) : (F ⊙ G).CountableZeros :=
  (countableZeros_comp_iff hF).mpr hG

/-- An existing composite proof controls each fiber over an outer zero without
any countability assumption on the outer zero set. -/
theorem countable_fiber {F G : RFunction} (h : (F ⊙ G).CountableZeros)
    {y : ℝ} (hy : y ∈ F.zeroSet) : (G.fiber y).Countable :=
  Set.Countable.mono (fiber_subset_zeroSet_comp hy) h

theorem comp_of_injOn {F G : RFunction} (hF : F.CountableZeros)
    (hG : Set.InjOn G.map G.domain) : (F ⊙ G).CountableZeros :=
  hF.comp_of_countable_fibers (fun y _ => countable_fiber_of_injOn hG y)

theorem comp_of_injective {F G : RFunction} (hF : F.CountableZeros)
    (hG : Function.Injective G.map) : (F ⊙ G).CountableZeros :=
  hF.comp_of_injOn hG.injOn

theorem comp_of_empty {F : RFunction} (h : F.zeroSet = ∅) (G : RFunction) :
    (F ⊙ G).CountableZeros := by
  change (F ⊙ G).zeroSet.Countable
  rw [zeroSet_comp_of_empty h]
  exact Set.countable_empty

end CountableZeros

end RFunction
