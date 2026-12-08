/-
    «Calculus_21».Integral.Cut
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.RiemannSum

/-! # Cutting a Tagged Partition at an Interior Point -/

namespace RiemannPartition

section Append
variable {a b c : ℝ} (P : RiemannPartition a b) (Q : RiemannPartition b c)

/-- Join adjacent partitions, representing the shared endpoint only once. -/
noncomputable def append : RiemannPartition a c := {
  count := P.count + Q.count
  count_pos := by have := P.count_pos; omega
  point := fun i => if i ≤ P.count then P.point i else Q.point (i - P.count)
  left_end := by simp [P.left_end]
  right_end := by
    have hq := Q.count_pos
    simp [show ¬ P.count + Q.count ≤ P.count by omega, Q.right_end]
  increasing := by
    intro i j hij hj
    by_cases hi : i ≤ P.count
    · by_cases hj' : j ≤ P.count
      · simp only [hi, hj']
        exact P.increasing i j hij hj'
      · simp only [hi, hj']
        have hleft : P.point i ≤ b := (P.point_mem hi).2
        have hright : b < Q.point (j - P.count) := by
          have h := Q.increasing 0 (j - P.count) (by omega) (by omega)
          simpa only [Q.left_end] using h
        exact lt_of_le_of_lt hleft hright
    · have hj' : ¬ j ≤ P.count := by omega
      simp only [hi, hj']
      exact Q.increasing (i - P.count) (j - P.count) (by omega) (by omega)
  tag := fun i => if i < P.count then P.tag i else Q.tag (i - P.count)
  tag_mem := by
    intro i hi
    by_cases h : i < P.count
    · have hs : i + 1 ≤ P.count := by omega
      simpa only [h, h.le, hs, dite_true, if_pos] using P.tag_mem i h
    · have hs : ¬ i + 1 ≤ P.count := by omega
      have hq : i - P.count < Q.count := by omega
      have htag : (if i < P.count then P.tag i else Q.tag (i - P.count)) =
          Q.tag (i - P.count) := if_neg h
      rw [htag]
      have hr : i + 1 - P.count = (i - P.count) + 1 := by omega
      simp only [hs, hr]
      by_cases heq : i = P.count
      · subst i
        simp only [le_refl, Nat.sub_self, Nat.zero_add]
        simpa [P.right_end, Q.left_end] using Q.tag_mem 0 Q.count_pos
      · have hp : ¬ i ≤ P.count := by omega
        simp only [hp]
        exact Q.tag_mem (i - P.count) hq
}

theorem append_point_left (i : ℕ) (hi : i ≤ P.count) :
    (P.append Q).point i = P.point i := by
  change (if i ≤ P.count then P.point i else Q.point (i - P.count)) = _
  exact if_pos hi

theorem append_point_right (i : ℕ) (hi : i ≤ Q.count) :
    (P.append Q).point (P.count + i) = Q.point i := by
  by_cases hz : i = 0
  · subst i
    change (if P.count + 0 ≤ P.count then P.point (P.count + 0) else
      Q.point (P.count + 0 - P.count)) = Q.point 0
    simp [P.right_end, Q.left_end]
  · change (if P.count + i ≤ P.count then P.point (P.count + i) else
        Q.point (P.count + i - P.count)) = Q.point i
    simp [show ¬ P.count + i ≤ P.count by omega]

theorem append_width_left (i : ℕ) (hi : i < P.count) :
    (P.append Q).width i = P.width i := by
  unfold width
  rw [P.append_point_left Q (i + 1) (by omega), P.append_point_left Q i hi.le]

theorem append_width_right (i : ℕ) (hi : i < Q.count) :
    (P.append Q).width (P.count + i) = Q.width i := by
  unfold width
  rw [show P.count + i + 1 = P.count + (i + 1) by omega,
    P.append_point_right Q (i + 1) (by omega), P.append_point_right Q i hi.le]

theorem append_mesh_le {δ : ℝ} (hP : P.mesh ≤ δ) (hQ : Q.mesh ≤ δ) :
    (P.append Q).mesh ≤ δ := by
  apply mesh_le
  intro i hi
  by_cases h : i < P.count
  · rw [P.append_width_left Q i h]
    exact (P.width_le_mesh h).trans hP
  · change i < P.count + Q.count at hi
    have hi' : i - P.count < Q.count := by omega
    have heq : P.count + (i - P.count) = i := by
      have : P.count ≤ i := by omega
      omega
    rw [← heq, P.append_width_right Q _ hi']
    exact (Q.width_le_mesh hi').trans hQ

theorem append_mesh_lt {δ : ℝ} (hP : P.mesh < δ) (hQ : Q.mesh < δ) :
    (P.append Q).mesh < δ :=
  lt_of_le_of_lt (P.append_mesh_le Q (le_max_left _ _) (le_max_right _ _))
    (max_lt hP hQ)

theorem sum_append (F : RFunction) : (P.append Q).sum F = P.sum F + Q.sum F := by
  unfold sum
  change (∑ i ∈ Finset.range (P.count + Q.count),
    F.map ((P.append Q).tag i) * (P.append Q).width i) = _
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change F.map (if i < P.count then P.tag i else Q.tag (i - P.count)) *
      (P.append Q).width i = _
    rw [if_pos hi', P.append_width_left Q i hi']
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change F.map (if P.count + i < P.count then P.tag (P.count + i) else
      Q.tag (P.count + i - P.count)) * (P.append Q).width (P.count + i) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left, P.append_width_right Q i hi']

end Append

noncomputable def single {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Ioo a b)
    : RiemannPartition a b := {
  count := 1
  count_pos := by norm_num
  point := fun i => if i = 0 then a else b
  left_end := rfl
  right_end := rfl
  increasing := by
    intro i j hij hj
    have : i = 0 ∧ j = 1 := by omega
    rcases this with ⟨rfl, rfl⟩
    simpa using hab
  tag := fun _ => x
  tag_mem := by
    intro i hi
    have h0 : i = 0 := by omega
    subst i
    simpa using hx
}

theorem single_width {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Ioo a b)
    (i : ℕ) (hi : i < 1) : (single hab x hx).width i = b - a := by
  have : i = 0 := by omega
  subst i
  rfl

theorem single_mesh {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Ioo a b)
    : (single hab x hx).mesh = b - a := by
  classical
  exact single_width hab x hx _
    (Classical.choose_spec (single hab x hx).exists_max_width).1

theorem sum_single {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Ioo a b)
    (F : RFunction) : (single hab x hx).sum F = F.map x * (b - a) := by
  change (∑ i ∈ Finset.range 1, F.map x * (single hab x hx).width i) = _
  simp [single_width hab x hx 0 (by omega)]

/-- Remove the first cell from a partition with at least two cells. -/
noncomputable def tail {a b : ℝ} (P : RiemannPartition a b) (hn : 1 < P.count)
    : RiemannPartition (P.point 1) b := {
  count := P.count - 1
  count_pos := by omega
  point := fun i => P.point (i + 1)
  left_end := rfl
  right_end := by simp only [show P.count - 1 + 1 = P.count by omega, P.right_end]
  increasing := by
    intro i j hij hj
    exact P.increasing (i + 1) (j + 1) (by omega) (by omega)
  tag := fun i => P.tag (i + 1)
  tag_mem := by
    intro i hi
    simpa only [Nat.add_assoc] using (P.tag_mem (i + 1) (by omega))
}

theorem tail_width {a b : ℝ} (P : RiemannPartition a b) (hn : 1 < P.count)
    (i : ℕ) (_hi : i < P.count - 1) :
    (P.tail hn).width i = P.width (i + 1) := rfl

theorem tail_mesh_le {a b : ℝ} (P : RiemannPartition a b) (hn : 1 < P.count) :
    (P.tail hn).mesh ≤ P.mesh := by
  apply mesh_le
  intro i hi
  change i < P.count - 1 at hi
  rw [P.tail_width hn i hi]
  exact P.width_le_mesh (by omega)

theorem sum_tail {a b : ℝ} (P : RiemannPartition a b) (hn : 1 < P.count)
    (F : RFunction) :
    P.sum F = F.map (P.tag 0) * P.width 0 + (P.tail hn).sum F := by
  have hshift : (∑ i ∈ Finset.range (P.count - 1),
      F.map (P.tag (i + 1)) * P.width (i + 1)) = (P.tail hn).sum F := by
    unfold sum
    apply Finset.sum_congr rfl
    intro i hi
    change F.map (P.tag (i + 1)) * P.width (i + 1) =
      F.map (P.tag (i + 1)) * (P.tail hn).width i
    rw [P.tail_width hn i (Finset.mem_range.mp hi)]
  unfold sum
  rw [show P.count = 1 + (P.count - 1) by omega, Finset.sum_range_add]
  simp only [Finset.range_one, Finset.sum_singleton]
  simp only [Nat.add_comm 1]
  exact congrArg (F.map (P.tag 0) * P.width 0 + ·) hshift

private theorem cell_error {F : RFunction} {a b c x M : ℝ}
    (hab : a < b) (hc : c ∈ Ioo a b) (hx : x ∈ Ioo a b)
    (hM : ∀ y ∈ Ioo a b, |F.map y| ≤ M) :
    |F.map x * (b - a) - (F.map ((a + c) / 2) * (c - a) +
      F.map ((c + b) / 2) * (b - c))| ≤ 2 * M * (b - a) := by
  have h₁ := abs_le.mp (hM x hx)
  have h₂ := abs_le.mp (hM ((a + c) / 2) ⟨by linarith [hc.1], by linarith [hc.1, hc.2]⟩)
  have h₃ := abs_le.mp (hM ((c + b) / 2) ⟨by linarith [hc.1, hc.2], by linarith [hc.2]⟩)
  have hxlen := mul_le_mul_of_nonneg_right h₁.2 (le_of_lt (sub_pos.mpr hab))
  have hxlen' := mul_le_mul_of_nonneg_right h₁.1 (le_of_lt (sub_pos.mpr hab))
  have halen := mul_le_mul_of_nonneg_right h₂.2 (sub_nonneg.mpr hc.1.le)
  have halen' := mul_le_mul_of_nonneg_right h₂.1 (sub_nonneg.mpr hc.1.le)
  have hclen := mul_le_mul_of_nonneg_right h₃.2 (sub_nonneg.mpr hc.2.le)
  have hclen' := mul_le_mul_of_nonneg_right h₃.1 (sub_nonneg.mpr hc.2.le)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Splitting one cell changes the sum by at most twice the bound times the mesh. -/
theorem cut {a b c : ℝ} (P : RiemannPartition a b) (F : RFunction) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x ∈ Ioo a b, |F.map x| ≤ M)
    (hac : a < c) (hcb : c < b) :
    ∃ L : RiemannPartition a c, ∃ R : RiemannPartition c b,
      L.mesh ≤ P.mesh ∧ R.mesh ≤ P.mesh ∧
      |P.sum F - (L.sum F + R.sum F)| ≤ 2 * M * P.mesh := by
  generalize hn : P.count = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    have hi : P.point 0 = a := P.left_end
    by_cases hone : P.count = 1
    · let L := single hac ((a + c) / 2) ⟨by linarith, by linarith⟩
      let R := single hcb ((c + b) / 2) ⟨by linarith, by linarith⟩
      have hm : P.mesh = b - a := by
        have hall : ∀ j < P.count, P.width j = b - a := by
          intro j hj
          have h0 : j = 0 := by omega
          subst j
          unfold width
          rw [show 0 + 1 = P.count by omega, P.right_end, hi]
        classical
        exact hall _ (Classical.choose_spec P.exists_max_width).1
      refine ⟨L, R, ?_, ?_, ?_⟩
      · rw [single_mesh, hm]; linarith
      · rw [single_mesh, hm]; linarith
      · rw [P.sum_count_one hone, sum_single, sum_single, hm]
        exact cell_error (lt_trans hac hcb) ⟨hac, hcb⟩
          (P.tag_mem_Ioo (by omega : 0 < P.count)) hbound
    have htwo : 1 < P.count := by
      have hp := P.count_pos
      omega
    let t := P.point 1
    let T : RiemannPartition t b := P.tail htwo
    have hat : a < t := by
      have h := P.increasing 0 1 (by omega) (by omega)
      simpa only [hi] using h
    have htb : t < b := by
      have h := T.increasing 0 T.count T.count_pos (le_refl _)
      simpa only [T.left_end, T.right_end] using h
    have hwidth : P.width 0 = t - a := by unfold width; rw [hi]
    have htag : P.tag 0 ∈ Ioo a t :=
      ⟨hi.symm.trans_lt (P.tag_mem 0 (by omega)).1, (P.tag_mem 0 (by omega)).2⟩
    let H := single hat (P.tag 0) htag
    have hH : H.mesh ≤ P.mesh := by
      rw [single_mesh, ← hwidth]
      exact P.width_le_mesh (by omega)
    have hsum : P.sum F = H.sum F + T.sum F := by
      rw [P.sum_tail htwo, sum_single, hwidth]
    rcases lt_trichotomy c t with hct | hct | htc
    · let L := single hac ((a + c) / 2) ⟨by linarith, by linarith⟩
      let K := single hct ((c + t) / 2) ⟨by linarith, by linarith⟩
      let R := K.append T
      have hL : L.mesh ≤ P.mesh := by
        rw [single_mesh]
        have hw := P.width_le_mesh (by omega : 0 < P.count)
        rw [hwidth] at hw
        linarith
      have hK : K.mesh ≤ P.mesh := by
        rw [single_mesh]
        have hw := P.width_le_mesh (by omega : 0 < P.count)
        rw [hwidth] at hw
        linarith
      refine ⟨L, R, hL, K.append_mesh_le T hK (P.tail_mesh_le htwo), ?_⟩
      have herr := cell_error hat ⟨hac, hct⟩ htag
        (fun x hx => hbound x ⟨hx.1, hx.2.trans htb⟩)
      have hmul := mul_le_mul_of_nonneg_left (P.width_le_mesh (by omega : 0 < P.count))
        (show 0 ≤ 2 * M by positivity)
      rw [hwidth] at hmul
      change |P.sum F - (L.sum F + (K.append T).sum F)| ≤ _
      rw [hsum, sum_append, sum_single, sum_single, sum_single]
      have heq : F.map (P.tag 0) * (t - a) + T.sum F -
          (F.map ((a + c) / 2) * (c - a) +
            (F.map ((c + t) / 2) * (t - c) + T.sum F)) =
          F.map (P.tag 0) * (t - a) -
            (F.map ((a + c) / 2) * (c - a) + F.map ((c + t) / 2) * (t - c)) := by ring
      rw [heq]
      exact herr.trans hmul
    · subst c
      refine ⟨H, T, hH, P.tail_mesh_le htwo, ?_⟩
      rw [hsum, sub_self, abs_zero]
      have := P.mesh_pos
      positivity
    · have hbT : ∀ x ∈ Ioo t b, |F.map x| ≤ M :=
        fun x hx => hbound x ⟨hat.trans hx.1, hx.2⟩
      obtain ⟨L, R, hL, hR, herr⟩ := ih (P.count - 1) (by omega)
        T hbT htc hcb rfl
      refine ⟨H.append L, R, H.append_mesh_le L hH (hL.trans (P.tail_mesh_le htwo)),
        hR.trans (P.tail_mesh_le htwo), ?_⟩
      rw [hsum, sum_append]
      have heq : H.sum F + T.sum F - (H.sum F + L.sum F + R.sum F) =
          T.sum F - (L.sum F + R.sum F) := by ring
      rw [heq]
      exact herr.trans (mul_le_mul_of_nonneg_left (P.tail_mesh_le htwo)
        (show 0 ≤ 2 * M by positivity))

end RiemannPartition
