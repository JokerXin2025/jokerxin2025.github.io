/-
    «Calculus_21».Integral.Positive
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.RiemannSum
import «Calculus_21».Integral.Net.Cauchy


/-! # Positive-Orientation Riemann Integrals -/

namespace RiemannPartition
variable {a b : ℝ} (P : RiemannPartition a b)

theorem exists_cell_of_mem {x : ℝ} (hx : x ∈ Icc a b)
  : ∃ i < P.count, P.point i ≤ x ∧ x ≤ P.point (i + 1)
:= by
  have cells : ∀ n : ℕ, 0 < n → P.point 0 ≤ x → x ≤ P.point n →
      n ≤ P.count → ∃ i < n, P.point i ≤ x ∧ x ≤ P.point (i + 1) := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ n ih =>
      intro _ hl hr hn
      by_cases h : x ≤ P.point n
      · by_cases hz : n = 0
        · subst n
          exact ⟨0, by omega, hl, hr⟩
        · obtain ⟨i, hi, hli, hri⟩ := ih (by omega) hl h (by omega)
          exact ⟨i, by omega, hli, hri⟩
      · exact ⟨n, by omega, le_of_lt (lt_of_not_ge h), hr⟩
  exact cells P.count P.count_pos (by simpa [P.left_end] using hx.1)
    (by simpa [P.right_end] using hx.2) (le_refl _)

/-- Change one tag while retaining the division points. -/
noncomputable def replaceTag (i : ℕ) (_hi : i < P.count) (x : ℝ)
    (h_x : P.point i < x ∧ x < P.point (i + 1))
  : RiemannPartition a b
:= { P with
  tag := fun j => if j = i then x else P.tag j
  tag_mem := by
    intro j hj
    by_cases h : j = i
    · subst j
      simpa using h_x
    · simpa [h] using P.tag_mem j hj
}

theorem sum_replaceTag (F : RFunction) (i : ℕ) (hi : i < P.count) (x : ℝ)
    (h_x : P.point i < x ∧ x < P.point (i + 1))
  : (P.replaceTag i hi x h_x).sum F - P.sum F =
      (F.map x - F.map (P.tag i)) * P.width i
:= by
  unfold sum
  change (∑ j ∈ Finset.range P.count, F.map (if j = i then x else P.tag j) * P.width j) -
    (∑ j ∈ Finset.range P.count, F.map (P.tag j) * P.width j) = _
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    ring
  · intro j _ hji
    simp [hji]
  · simp [hi]

end RiemannPartition


/-- Domain coverage and convergence of all tagged Riemann sums. -/
def PositiveIntegral (F : RFunction) (a b value : ℝ) : Prop :=
  ∃ h_ab : a < b, Ioo a b ⊆ F.domain ∧
    haveI : Fact (a < b) := ⟨h_ab⟩
    NetLimit (fun P : RiemannPartition a b ↦ P.sum F) value

namespace PositiveIntegral
variable {F G : RFunction} {a b v w : ℝ}

theorem endpoints_lt (h : PositiveIntegral F a b v)
  : a < b
:= h.1

theorem domain (h : PositiveIntegral F a b v)
  : Ioo a b ⊆ F.domain
:= h.2.1

theorem unique (h₁ : PositiveIntegral F a b v) (h₂ : PositiveIntegral F a b w)
  : v = w
:= by
  letI : Fact (a < b) := ⟨h₁.1⟩
  exact h₁.2.2.unique h₂.2.2

theorem mesh_iff
  : PositiveIntegral F a b v ↔ a < b ∧ Ioo a b ⊆ F.domain ∧
      ∀ ε > 0, ∃ δ > 0, ∀ P : RiemannPartition a b,
        P.mesh < δ → |P.sum F - v| < ε
:= by
  constructor
  · rintro ⟨hab, hdom, hlim⟩
    exact ⟨hab, hdom, fun ε hε => by
      obtain ⟨P, hP⟩ := hlim ε hε
      exact ⟨P.mesh, P.mesh_pos, fun Q hQ => hP Q (le_of_lt hQ)⟩⟩
  · rintro ⟨hab, hdom, hlim⟩
    refine ⟨hab, hdom, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := hlim ε hε
    obtain ⟨P, hP⟩ := RiemannPartition.exists_mesh_lt hab hδ
    exact ⟨P, fun Q hQ => hnear Q (lt_of_le_of_lt hQ hP)⟩

theorem congr (h : PositiveIntegral F a b v)
    (h_dom : Ioo a b ⊆ G.domain)
    (h_eq : ∀ x ∈ Ioo a b, F.map x = G.map x)
  : PositiveIntegral G a b v
:= by
  letI : Fact (a < b) := ⟨h.1⟩
  refine ⟨h.1, h_dom, h.2.2.congr ?_⟩
  obtain ⟨P⟩ := NetDomain.nonempty (Index := RiemannPartition a b)
  exact ⟨P, fun Q _ => Q.sum_congr h_eq⟩

theorem const (c : ℝ) (h_ab : a < b)
  : PositiveIntegral (Const c) a b (c * (b - a))
:= by
  refine ⟨h_ab, fun _ _ => trivial, ?_⟩
  letI : Fact (a < b) := ⟨h_ab⟩
  apply (NetLimit.const (Index := RiemannPartition a b) (C := c * (b - a))).congr
  obtain ⟨P⟩ := NetDomain.nonempty (Index := RiemannPartition a b)
  exact ⟨P, fun Q _ => (Q.sum_const c).symm⟩

theorem add (hF : PositiveIntegral F a b v) (hG : PositiveIntegral G a b w)
  : PositiveIntegral (F + G) a b (v + w)
:= by
  letI : Fact (a < b) := ⟨hF.1⟩
  refine ⟨hF.1, fun x hx => ⟨hF.domain hx, hG.domain hx⟩, ?_⟩
  apply (hF.2.2.add hG.2.2).congr
  obtain ⟨P⟩ := NetDomain.nonempty (Index := RiemannPartition a b)
  exact ⟨P, fun Q _ => (Q.sum_add F G).symm⟩

theorem smul (c : ℝ) (h : PositiveIntegral F a b v)
  : PositiveIntegral (c • F) a b (c * v)
:= by
  letI : Fact (a < b) := ⟨h.1⟩
  refine ⟨h.1, h.domain, ?_⟩
  apply (h.2.2.smul (C := c)).congr
  obtain ⟨P⟩ := NetDomain.nonempty (Index := RiemannPartition a b)
  exact ⟨P, fun Q _ => (Q.sum_smul c F).symm⟩

theorem mono (hF : PositiveIntegral F a b v) (hG : PositiveIntegral G a b w)
    (h_le : ∀ x ∈ Ioo a b, F.map x ≤ G.map x)
  : v ≤ w
:= by
  letI : Fact (a < b) := ⟨hF.1⟩
  apply sub_nonneg.mp
  apply (hG.2.2.sub hF.2.2).preservesNonneg
  obtain ⟨P⟩ := NetDomain.nonempty (Index := RiemannPartition a b)
  exact ⟨P, fun Q _ => sub_nonneg.mpr (Q.sum_mono h_le)⟩

theorem cauchy_iff (h_ab : a < b) (h_dom : Ioo a b ⊆ F.domain)
  : (∃ v, PositiveIntegral F a b v) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ P Q : RiemannPartition a b,
        P.mesh < δ → Q.mesh < δ → |P.sum F - Q.sum F| < ε
:= by
  letI : Fact (a < b) := ⟨h_ab⟩
  constructor
  · rintro ⟨v, hv⟩
    intro ε hε
    obtain ⟨R, hR⟩ := hv.2.2.cauchy ε hε
    exact ⟨R.mesh, R.mesh_pos, fun P Q hP hQ =>
      hR P Q (le_of_lt hP) (le_of_lt hQ)⟩
  · intro h
    have hc : NetCauchy (fun P : RiemannPartition a b => P.sum F) := by
      intro ε hε
      obtain ⟨δ, hδ, hnear⟩ := h ε hε
      obtain ⟨R, hR⟩ := RiemannPartition.exists_mesh_lt h_ab hδ
      exact ⟨R, fun P Q hP hQ =>
        hnear P Q (lt_of_le_of_lt hP hR) (lt_of_le_of_lt hQ hR)⟩
    obtain ⟨v, hv⟩ := hc.converges
    exact ⟨v, h_ab, h_dom, hv⟩

/-- Convergence for all interior tags forces boundedness on the open interval. -/
theorem bounded (h : PositiveIntegral F a b v)
  : ∃ M > 0, ∀ x ∈ Ioo a b, |F.map x| < M
:= by
  obtain ⟨δ, hδ, h_near⟩ := (mesh_iff.mp h).2.2 1 zero_lt_one
  obtain ⟨P, hP⟩ := RiemannPartition.exists_mesh_lt h.1 hδ
  let bound : ℕ → ℝ := fun i => |F.map (P.tag i)| + 2 / P.width i
  have h_ne : (Finset.range P.count).Nonempty :=
    ⟨0, Finset.mem_range.mpr P.count_pos⟩
  obtain ⟨k, hk_mem, hk⟩ := Finset.exists_max_image (Finset.range P.count) bound h_ne
  have hk_lt : k < P.count := Finset.mem_range.mp hk_mem
  let B := ∑ j ∈ Finset.range (P.count + 1), |F.map (P.point j)|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hpoint : ∀ j ≤ P.count, |F.map (P.point j)| ≤ B := fun j hj =>
    Finset.single_le_sum (fun i _ => abs_nonneg (F.map (P.point i)))
      (Finset.mem_range.mpr (by omega))
  have hkpos : 0 < bound k := by dsimp [bound]; have := P.width_pos hk_lt; positivity
  refine ⟨bound k + B + 1, by positivity, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hleft, hright⟩ := P.exists_cell_of_mem ⟨hx.1.le, hx.2.le⟩
    by_cases hl : P.point i = x
    · have := hpoint i (by omega); rw [hl] at this; linarith
    by_cases hr : x = P.point (i + 1)
    · have := hpoint (i + 1) (by omega); rw [← hr] at this; linarith
    have hxi : P.point i < x ∧ x < P.point (i + 1) :=
      ⟨lt_of_le_of_ne hleft hl, lt_of_le_of_ne hright hr⟩
    let Q := P.replaceTag i hi x hxi
    have hQ : Q.mesh < δ := hP
    have hp := abs_lt.mp (h_near P hP)
    have hq := abs_lt.mp (h_near Q hQ)
    have hdiff : |Q.sum F - P.sum F| < 2 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    change |(P.replaceTag i hi x hxi).sum F - P.sum F| < 2 at hdiff
    rw [P.sum_replaceTag, abs_mul, abs_of_pos (P.width_pos hi)] at hdiff
    have hd := (lt_div_iff₀ (P.width_pos hi)).mpr hdiff
    have htri : |F.map x| ≤ |F.map x - F.map (P.tag i)| + |F.map (P.tag i)| := by
      calc
        |F.map x| = |(F.map x - F.map (P.tag i)) + F.map (P.tag i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hmax := hk i (Finset.mem_range.mpr hi)
    change |F.map (P.tag i)| + 2 / P.width i ≤ bound k at hmax
    linarith

end PositiveIntegral
