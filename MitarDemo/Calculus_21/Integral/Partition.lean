/-
    «Calculus_21».Integral.Partition
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Net.Defs


structure RiemannPartition (a b : ℝ) where
  count : ℕ
  count_pos : count > 0
  point : ℕ → ℝ
  left_end : point 0 = a
  right_end : point count = b
  increasing : ∀ i j, i < j → j ≤ count → point i < point j
  tag : ℕ → ℝ
  tag_mem : ∀ i < count, point i < tag i ∧ tag i < point (i + 1)

lemma sum_differences {n : ℕ} {f : ℕ → ℝ}
  : ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0
:= by
  induction n with
  | zero => rw [Finset.range_zero]; grind
  | succ n ih => rw [Finset.sum_range_succ, ih]; grind

namespace RiemannPartition
variable {n : ℕ} {a b : ℝ} (P : RiemannPartition a b)

def width (n : ℕ) : ℝ :=
  P.point (n + 1) - P.point n

lemma width_pos (hi : n < P.count)
  : P.width n > 0
:= sub_pos.mpr (P.increasing _ _ (by omega) (by omega))

lemma sum_width
  : ∑ i ∈ Finset.range P.count, P.width i = b - a
:= by
  unfold width
  rw [sum_differences, P.left_end, P.right_end]

theorem point_mem (hi : n ≤ P.count)
  : P.point n ∈ Icc a b
:= by
  constructor
  · rcases eq_or_lt_of_le (Nat.zero_le n) with h | h
    · simp [← h, P.left_end]
    · simpa only [P.left_end] using (P.increasing 0 n h hi).le
  · rcases eq_or_lt_of_le hi with h | h
    · simp only [h, P.right_end, Std.le_refl]
    · simpa only [P.right_end] using (P.increasing n P.count h (le_refl _)).le

theorem exists_max_width
  : ∃ i < P.count, ∀ j < P.count, P.width j ≤ P.width i
:= by
  have h_ne : (Finset.range P.count).Nonempty :=
    ⟨0, Finset.mem_range.mpr P.count_pos⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range P.count) P.width h_ne
  exact ⟨i, Finset.mem_range.mp hi, fun j hj => hmax j (Finset.mem_range.mpr hj)⟩

open Classical in section

noncomputable def mesh : ℝ := P.width (choose P.exists_max_width)

theorem width_le_mesh (hi : n < P.count)
  : P.width n ≤ P.mesh
:= (choose_spec P.exists_max_width).2 n hi

theorem mesh_pos
  : P.mesh > 0
:= P.width_pos (choose_spec P.exists_max_width).1

theorem mesh_le {δ : ℝ} (h : ∀ i < P.count, P.width i ≤ δ)
  : P.mesh ≤ δ
:= h _ (choose_spec P.exists_max_width).1

end

/-- Equally spaced points; this construction requires a positive number of cells. -/
noncomputable def uniform (n : ℕ) (h_ab : a < b) (h_n : 0 < n)
    : RiemannPartition a b
:= {
  count := n
  count_pos := h_n
  point := fun i ↦ a + (b - a) * i / n
  left_end := by grind
  right_end := by
    have hn : n ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h_n)
    simp [hn]
  increasing := by
    intro i j hij _
    have hn : (0 : ℝ) < n := by exact_mod_cast h_n
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    linarith [div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left hij' (sub_pos.mpr h_ab)) hn]
  tag := fun i ↦ (a + (b - a) * i / n + (a + (b - a) * (i + 1) / n)) / 2
  tag_mem := by
    intro i _
    have hw : 0 < (b - a) / n := div_pos (sub_pos.mpr h_ab) (by exact_mod_cast h_n)
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div]
    constructor <;> linarith
}

theorem uniform_width (h_ab : a < b) (h_n : 0 < n)
    (i : ℕ) (_hi : i < n)
  : (uniform n h_ab h_n).width i = (b - a) / n
:= by
  unfold width uniform
  simp only [Nat.cast_add, Nat.cast_one]
  ring

open Classical in
theorem uniform_mesh (h_ab : a < b) (h_n : 0 < n)
  : (uniform n h_ab h_n).mesh = (b - a) / n
:= by
  exact uniform_width h_ab h_n _ (choose_spec (uniform n h_ab h_n).exists_max_width).1

theorem tag_mem_Ioo (hi : n < P.count)
  : P.tag n ∈ Ioo a b
:= ⟨lt_of_le_of_lt (P.point_mem (by omega : n ≤ P.count)).1 (P.tag_mem n hi).1,
    lt_of_lt_of_le (P.tag_mem n hi).2 (P.point_mem (by omega : n + 1 ≤ P.count)).2⟩

theorem tag_mem_Icc (hi : n < P.count)
  : P.tag n ∈ Icc a b
:= ⟨(P.tag_mem_Ioo hi).1.le, (P.tag_mem_Ioo hi).2.le⟩

theorem exists_mesh_lt (h_ab : a < b) {δ : ℝ} (h_δ : 0 < δ)
  : ∃ P : RiemannPartition a b, P.mesh < δ
:= by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (div_pos (sub_pos.mpr h_ab) h_δ) hn
    exact_mod_cast this
  exists RiemannPartition.uniform n h_ab hn_pos
  rw [RiemannPartition.uniform_mesh]
  have hn_real : (0 : ℝ) < n := by exact_mod_cast hn_pos
  apply (div_lt_iff₀ hn_real).mpr
  have h := (div_lt_iff₀ h_δ).mp hn
  linarith

instance instDirected {a b : ℝ} [h_ab : Fact (a < b)]
  : NetDomain (RiemannPartition a b)
where
  nonempty := ⟨uniform 1 h_ab.out (by norm_num)⟩
  rel := fun P Q => Q.mesh ≤ P.mesh
  refl := fun _ => by rfl
  trans := fun _ _ _ h₁ h₂ => le_trans h₂ h₁
  upper := by
    intro P Q
    obtain ⟨R, hR⟩ := exists_mesh_lt h_ab.out (lt_min P.mesh_pos Q.mesh_pos)
    exists R
    script_split_and
    · exact le_trans (le_of_lt hR) (min_le_left _ _)
    · exact le_trans (le_of_lt hR) (min_le_right _ _)

end RiemannPartition
