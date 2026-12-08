/-
    «Calculus_21».Integral.Comparison
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Positive

/-! # Comparing Partitions by the Lengths of Overlapping Cells -/

/-- The length shared by two closed intervals. -/
noncomputable def overlap (l r u v : ℝ) : ℝ := max 0 (min r v - max l u)

theorem overlap_nonneg (l r u v : ℝ) : 0 ≤ overlap l r u v := le_max_left _ _

theorem overlap_comm (l r u v : ℝ) : overlap l r u v = overlap u v l r := by
  simp only [overlap, min_comm, max_comm]

private theorem overlap_difference {l r u v : ℝ} (hlr : l ≤ r) (huv : u ≤ v) :
    overlap l r u v = min r (max l v) - min r (max l u) := by
  unfold overlap
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem sum_overlap {a b : ℝ} (P : RiemannPartition a b) {l r : ℝ}
    (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
    (∑ i ∈ Finset.range P.count, overlap l r (P.point i) (P.point (i + 1))) = r - l := by
  have h_each : ∀ i < P.count,
      overlap l r (P.point i) (P.point (i + 1)) =
        min r (max l (P.point (i + 1))) - min r (max l (P.point i)) :=
    fun i hi => overlap_difference hlr (le_of_lt (P.increasing i (i + 1)
      (by omega) (by omega)))
  calc
    _ = ∑ i ∈ Finset.range P.count,
        (min r (max l (P.point (i + 1))) - min r (max l (P.point i))) :=
      Finset.sum_congr rfl (fun i hi => h_each i (Finset.mem_range.mp hi))
    _ = _ := by
      rw [@sum_differences P.count (fun i => min r (max l (P.point i)))]
      rw [P.right_end, P.left_end, max_eq_right (le_trans hlr hrb), min_eq_left hrb,
        max_eq_left hal, min_eq_right hlr]

namespace RiemannPartition
variable {a b : ℝ}

/-- An overlap can contribute only when the two tags are close. -/
theorem tag_dist_of_overlap_pos (P Q : RiemannPartition a b)
    {i j : ℕ} (hi : i < P.count) (hj : j < Q.count)
    (h : 0 < overlap (P.point i) (P.point (i + 1))
      (Q.point j) (Q.point (j + 1))) :
    |P.tag i - Q.tag j| ≤ P.mesh + Q.mesh := by
  have hcross : max (P.point i) (Q.point j) <
      min (P.point (i + 1)) (Q.point (j + 1)) := by
    unfold overlap at h
    have := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
    linarith
  have h₁ := (lt_of_le_of_lt (le_max_left _ _) hcross).trans_le (min_le_right _ _)
  have h₂ := (lt_of_le_of_lt (le_max_right _ _) hcross).trans_le (min_le_left _ _)
  have hp := P.tag_mem i hi
  have hq := Q.tag_mem j hj
  have hwp := P.width_le_mesh hi
  have hwq := Q.width_le_mesh hj
  unfold width at hwp hwq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparing two sums uses only finite sums of overlap lengths. -/
theorem sum_sub_eq_overlap (P Q : RiemannPartition a b) (F : RFunction) :
    P.sum F - Q.sum F =
      ∑ i ∈ Finset.range P.count, ∑ j ∈ Finset.range Q.count,
        (F.map (P.tag i) - F.map (Q.tag j)) *
          overlap (P.point i) (P.point (i + 1)) (Q.point j) (Q.point (j + 1)) := by
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · unfold sum
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← Finset.mul_sum, sum_overlap Q (P.point_mem (by omega : i ≤ P.count)).1
      (le_of_lt (P.increasing i (i + 1) (by omega) (by omega)))
      (P.point_mem (by omega : i + 1 ≤ P.count)).2]
    rfl
  · rw [Finset.sum_comm]
    unfold sum
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← Finset.mul_sum]
    simp_rw [overlap_comm (P.point _) (P.point _)]
    rw [sum_overlap P (Q.point_mem (by omega : j ≤ Q.count)).1
      (le_of_lt (Q.increasing j (j + 1) (by omega) (by omega)))
      (Q.point_mem (by omega : j + 1 ≤ Q.count)).2]
    rfl

theorem abs_sum_sub_le (P Q : RiemannPartition a b) (F : RFunction) {η : ℝ}
    (_hη : 0 ≤ η)
    (h_close : ∀ i < P.count, ∀ j < Q.count,
      0 < overlap (P.point i) (P.point (i + 1))
        (Q.point j) (Q.point (j + 1)) →
        |F.map (P.tag i) - F.map (Q.tag j)| ≤ η) :
    |P.sum F - Q.sum F| ≤ η * (b - a) := by
  rw [sum_sub_eq_overlap]
  have hterm : ∀ i < P.count, ∀ j < Q.count,
      |(F.map (P.tag i) - F.map (Q.tag j)) *
        overlap (P.point i) (P.point (i + 1)) (Q.point j) (Q.point (j + 1))| ≤
      η * overlap (P.point i) (P.point (i + 1))
        (Q.point j) (Q.point (j + 1)) := by
    intro i hi j hj
    let w := overlap (P.point i) (P.point (i + 1)) (Q.point j) (Q.point (j + 1))
    have hw : 0 ≤ w := overlap_nonneg _ _ _ _
    by_cases hp : 0 < w
    · rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (h_close i hi j hj hp) hw
    · have hz : w = 0 := le_antisymm (le_of_not_gt hp) hw
      change |(_ : ℝ) * w| ≤ η * w
      simp only [hz, mul_zero, abs_zero, le_refl]
  calc
    _ ≤ ∑ i ∈ Finset.range P.count, ∑ j ∈ Finset.range Q.count,
        |(F.map (P.tag i) - F.map (Q.tag j)) *
          overlap (P.point i) (P.point (i + 1)) (Q.point j) (Q.point (j + 1))| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i ∈ Finset.range P.count, ∑ j ∈ Finset.range Q.count,
        η * overlap (P.point i) (P.point (i + 1))
          (Q.point j) (Q.point (j + 1)) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj =>
        hterm i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)))
    _ = η * (b - a) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have heq : ∀ i < P.count,
          (∑ j ∈ Finset.range Q.count,
            overlap (P.point i) (P.point (i + 1))
              (Q.point j) (Q.point (j + 1))) = P.width i :=
        fun i hi => sum_overlap Q (P.point_mem (by omega : i ≤ P.count)).1
          (le_of_lt (P.increasing i (i + 1) (by omega) (by omega)))
          (P.point_mem (by omega : i + 1 ≤ P.count)).2
      rw [← P.sum_width]
      apply Finset.sum_congr rfl
      intro i hi
      exact heq i (Finset.mem_range.mp hi)

end RiemannPartition

theorem PositiveIntegral.of_uniform (F : RFunction) {a b : ℝ} (hab : a < b)
    (hdom : Icc a b ⊆ F.domain)
    (h_uniform : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |x - y| < δ → |F.map x - F.map y| < ε) :
    ∃ v, PositiveIntegral F a b v := by
  apply (PositiveIntegral.cauchy_iff hab (fun x hx => hdom ⟨hx.1.le, hx.2.le⟩)).mpr
  intro ε hε
  let η := ε / (2 * (b - a))
  have hη : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hclose⟩ := h_uniform η hη
  refine ⟨δ / 2, by positivity, fun P Q hP hQ => ?_⟩
  have hbound := P.abs_sum_sub_le Q F (le_of_lt hη) (fun i hi j hj hij =>
    le_of_lt (hclose _ (P.tag_mem_Icc hi) _ (Q.tag_mem_Icc hj)
      (lt_of_le_of_lt (P.tag_dist_of_overlap_pos Q hi hj hij) (by linarith))))
  have heq : η * (b - a) = ε / 2 := by
    dsimp [η]
    field_simp [ne_of_gt (sub_pos.mpr hab)]
  rw [heq] at hbound
  linarith
