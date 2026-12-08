/-
    «Calculus_21».Integral.RiemannSum
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Partition

/-! # Riemann Sums of RFunctions -/

namespace RiemannPartition
variable {a b : ℝ}

noncomputable def sum (P : RiemannPartition a b) (F : RFunction) : ℝ :=
  ∑ i ∈ Finset.range P.count, F.map (P.tag i) * P.width i

theorem sum_const (P : RiemannPartition a b) (c : ℝ)
    : P.sum (Const c) = c * (b - a) := by
  change (∑ i ∈ Finset.range P.count, c * P.width i) = c * (b - a)
  rw [← Finset.mul_sum, P.sum_width]

theorem sum_count_one (P : RiemannPartition a b) (hn : P.count = 1) (F : RFunction)
    : P.sum F = F.map (P.tag 0) * (b - a) := by
  have hsum : P.sum F = F.map (P.tag 0) * P.width 0 := by
    simp [sum, hn]
  rw [hsum]
  congr 1
  unfold width
  rw [show 0 + 1 = P.count by omega, P.right_end, P.left_end]

theorem sum_add (P : RiemannPartition a b) (F G : RFunction)
    : P.sum (F + G) = P.sum F + P.sum G := by
  change (∑ i ∈ Finset.range P.count,
    (F.map (P.tag i) + G.map (P.tag i)) * P.width i) = _
  simp only [add_mul, Finset.sum_add_distrib, sum]

theorem sum_smul (P : RiemannPartition a b) (c : ℝ) (F : RFunction)
    : P.sum (c • F) = c * P.sum F := by
  change (∑ i ∈ Finset.range P.count, (c * F.map (P.tag i)) * P.width i) = _
  simp only [mul_assoc, ← Finset.mul_sum, sum]

theorem sum_congr (P : RiemannPartition a b) {F G : RFunction}
    (h_eq : ∀ x ∈ Ioo a b, F.map x = G.map x) : P.sum F = P.sum G := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h_eq _ (P.tag_mem_Ioo (Finset.mem_range.mp hi))]

theorem sum_mono (P : RiemannPartition a b) {F G : RFunction}
    (h_le : ∀ x ∈ Ioo a b, F.map x ≤ G.map x) : P.sum F ≤ P.sum G := by
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (h_le _ (P.tag_mem_Ioo hi'))
    (le_of_lt (P.width_pos hi'))

theorem abs_sum_le (P : RiemannPartition a b) {F : RFunction} {M : ℝ}
    (h_bound : ∀ x ∈ Ioo a b, |F.map x| ≤ M)
    : |P.sum F| ≤ M * (b - a) := by
  have h_upper : P.sum F ≤ P.sum (Const M) :=
    P.sum_mono (fun x hx => (abs_le.mp (h_bound x hx)).2)
  have h_lower : P.sum (Const (-M)) ≤ P.sum F :=
    P.sum_mono (fun x hx => (abs_le.mp (h_bound x hx)).1)
  rw [P.sum_const] at h_upper h_lower
  exact abs_le.mpr ⟨by linarith, h_upper⟩

end RiemannPartition
