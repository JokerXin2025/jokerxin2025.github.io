/-
    «Calculus_21».Limit.Defs.Seq
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude.Real'


#page title { Sequence Limits }


#page sub title (label := SeqLimitDefs) { Definition }

/-
section
variable {Da : NSet} (a : RSequence Da)

/-- The limit of real-valued sequence `a` is `L`. -/
def SeqLimit (L : ℝ) : Prop :=
  Da.isInfinite
  ∧ ∀ ε > 0, ∃ N : ℕ,
    ∀ n : Da, n > N → a n ∈ Nbho L ε

/-- Real-valued sequence `a` converges. -/
def RSequence.converges : Prop :=
  ∃ L : ℝ, SeqLimit a L

/-- Real-valued sequence `a` diverges. -/
def RSequence.diverges : Prop :=
  ¬ a.converges

end


#page sub title (label := SeqLimitProps) { Basic Properties }

section
variable {L₁ L₂ : ℝ} {Da Db : NSet} (a : RSequence Da) (b : RSequence Db)

private lemma LimitUniqueLemma
    (h : ∀ ε > 0, ∃ y : ℝ, y ∈ Nbho L₁ ε ∧ y ∈ Nbho L₂ ε)
  : L₁ = L₂
:= by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rcases h ((L₂ - L₁) / 3) (by linarith) with ⟨y, h1, h2⟩
    rcases h1 with ⟨h1l, h1r⟩
    rcases h2 with ⟨h2l, h2r⟩
    linarith
  · rcases h ((L₁ - L₂) / 3) (by linarith) with ⟨y, h1, h2⟩
    rcases h1 with ⟨h1l, h1r⟩
    rcases h2 with ⟨h2l, h2r⟩
    linarith

/-- Uniqueness of RSequence Limit -/
theorem SeqLimit.unique
    (h₁ : SeqLimit a L₁) (h₂ : SeqLimit a L₂)
  : L₁ = L₂
:= sorry /-by
  apply LimitUniqueLemma
  intro ε h_ε
  rcases h₁.2 ε h_ε with ⟨N₁, hN₁⟩
  rcases h₂.2 ε h_ε with ⟨N₂, hN₂⟩
  exists a (max N₁ N₂ + 1)
  constructor
  · exact hN₁ _ (by omega)
  · exact hN₂ _ (by omega)-/

/-- A sequence converging to a nonzero value is eventually nonzero. -/
theorem SeqLimit.EventuallyNeZero
    (h_lim : SeqLimit a L₁) (h_L₁ : L₁ ≠ 0)
  : ∃ N : ℕ, ∀ n : Da, n > N → a n ≠ 0
:= by
  rcases h_lim.2 |L₁| (abs_pos.mpr h_L₁) with ⟨N, hmap⟩
  refine ⟨N, fun n hn hzero => ?_⟩
  have hnear := hmap n hn
  rw [Nbho_abs, hzero, zero_sub, abs_neg] at hnear
  exact lt_irrefl |L₁| hnear

/-- Boundedness of Convergent RSequence -/
theorem SeqLimit_Bounded
    (h_conv : a.converges)
  : a.isBounded
:= sorry /-by
  rcases h_conv with ⟨L, hL⟩
  rcases hL with ⟨hfinal, hlim⟩
  simp only [RSequence.isBounded, hfinal]
  rcases hlim 1 (by norm_num) with ⟨N, hN⟩
  let s : Finset ℕ := range (N + 1)
  have hs : s.Nonempty := by
    dsimp [s]
    exact ⟨0, by simp⟩
  rcases Finset.exists_max_image s (fun n => |a n|) hs with ⟨k, hk, hmax⟩
  let M : ℝ := |a k| + |L| + 2
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro n hn
  by_cases hnN : n ≤ N
  · have hmem : n ∈ s := by
      dsimp [s]
      exact Finset.mem_range.mpr (by omega)
    have hle : |A.map n| ≤ |A.map k| := hmax n hmem
    dsimp [M]
    linarith [abs_nonneg L]
  · have hnear := hN n (by omega)
    rw [Nbho_abs] at hnear
    have htri : |A.map n| ≤ |A.map n - L| + |L| := by
      calc
        |A.map n| = |(A.map n - L) + L| := by ring_nf
        _ ≤ |A.map n - L| + |L| := abs_add_le _ _
    dsimp [M]
    linarith [abs_nonneg (A.map k)]-/

/-- Congruence of RSequence Limit -/
theorem SeqLimit.ncongr
    (h_lim : SeqLimit a L₁)
    (h_Db : Db.isInfinite)
    (h_congr : ∃ N : ℕ,
      ∃ h_Da : ∀ n > N, n ∈ Da,
      ∃ h_Db : ∀ n > N, n ∈ Db,
        ∀ n : ℕ, ∀ h_N : n > N,
          a ⟨n, h_Da n h_N⟩ = b ⟨n, h_Db n h_N⟩)
  : SeqLimit b L₁
:= sorry

end
-/
