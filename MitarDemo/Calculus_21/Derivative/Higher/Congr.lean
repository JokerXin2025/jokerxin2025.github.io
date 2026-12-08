/-
    «Calculus_21».Derivative.Higher.Congr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs


/-! # Congruence and Domain of Higher Derivatives -/

namespace NthDeriv
variable {n : ℕ} {F G : RFunction} {x d : ℝ}

/-- A derivative depends on the center value and on the map in a deleted
    neighborhood; the target function supplies its own local domain. -/
theorem deriv_congr
    (h : Deriv F x d)
    (hcenter : F.map x = G.map x)
    (hmap : ∃ δ > 0, ∀ y ∈ Nbho x δ, F.map y = G.map y)
    (hdom : ∃ δ > 0, Nbhd x δ ⊆ G.domain)
  : Deriv G x d := by
  rcases hmap with ⟨δ, hδ, heq⟩
  unfold Deriv at h ⊢
  apply FuncLimit.Congr h
  rcases hdom with ⟨η, hη, hGdom⟩
  refine ⟨min δ η, lt_min hδ hη, ?_, ?_⟩
  · intro y hy
    have hyη : y ∈ Nbhd x η := by
      rcases hy with ⟨hlo, hhi, hne⟩
      exact ⟨by linarith [min_le_right δ η],
        by linarith [min_le_right δ η], hne⟩
    exact ⟨⟨⟨hGdom hyη, trivial⟩, ⟨trivial, trivial⟩⟩,
      sub_ne_zero.mpr hy.2.2⟩
  · intro y hy
    have hyδ : y ∈ Nbho x δ := by
      rcases hy with ⟨hlo, hhi, _⟩
      exact ⟨by linarith [min_le_left δ η],
        by linarith [min_le_left δ η]⟩
    change (F.map y - F.map x) / (y - x) =
      (G.map y - G.map x) / (y - x)
    rw [heq y hyδ, hcenter]

/-- The value of an existing higher derivative agrees with the derivative operator. -/
theorem eq_nthDiff_map (h : NthDeriv n F x d)
  : (NthDiff n F).map x = d := by
  classical
  cases n with
  | zero => exact h.1
  | succ n =>
    change (Diff (NthDiff n F)).map x = d
    have hd : (NthDiff n F).isDerivableAt x := ⟨d, h.deriv⟩
    change (if h' : (NthDiff n F).isDerivableAt x then Classical.choose h' else 0) = d
    rw [dif_pos hd]
    exact FuncLimit.unique (Classical.choose_spec hd) h.deriv

/-- Exact equality of partial functions preserves all orders of derivative. -/
theorem congr (hFG : F = G) (h : NthDeriv n F x d)
  : NthDeriv n G x d := hFG ▸ h

/-- Locally equal maps have the same iterated derivative operators on a
    smaller neighborhood when both partial functions have local domains. -/
private theorem nthDiff_local
    (hmap : ∃ δ > 0, ∀ y ∈ Nbho x δ, F.map y = G.map y)
    (hFdom : ∃ δ > 0, Nbho x δ ⊆ F.domain)
    (hGdom : ∃ δ > 0, Nbho x δ ⊆ G.domain)
  : ∀ n, ∃ δ > 0, ∀ y ∈ Nbho x δ,
      (NthDiff n F).map y = (NthDiff n G).map y ∧
      (y ∈ (NthDiff n F).domain ↔ y ∈ (NthDiff n G).domain) := by
  intro n
  induction n with
  | zero =>
    rcases hmap with ⟨δ, hδ, hmap⟩
    rcases hFdom with ⟨η, hη, hF⟩
    rcases hGdom with ⟨ζ, hζ, hG⟩
    refine ⟨min δ (min η ζ), lt_min hδ (lt_min hη hζ), ?_⟩
    intro y hy
    have hsub {r s : ℝ} (hrs : r ≤ s) (hy : y ∈ Nbho x r) : y ∈ Nbho x s := by
      rcases hy with ⟨hl, hr⟩
      exact ⟨by linarith, by linarith⟩
    exact ⟨hmap y (hsub (min_le_left _ _) hy),
      iff_of_true (hF (hsub (le_trans (min_le_right _ _) (min_le_left _ _)) hy))
        (hG (hsub (le_trans (min_le_right _ _) (min_le_right _ _)) hy))⟩
  | succ n ih =>
    rcases ih with ⟨δ, hδ, hloc⟩
    refine ⟨δ / 2, by positivity, ?_⟩
    intro y hy
    have hnear : ∀ z ∈ Nbho y (δ / 2), z ∈ Nbho x δ := by
      intro z hz
      rw [Nbho_abs] at hy hz ⊢
      have htri : |z - x| ≤ |z - y| + |y - x| := by
        calc
          |z - x| = |(z - y) + (y - x)| := by congr 1; ring
          _ ≤ |z - y| + |y - x| := abs_add_le _ _
      linarith
    have hcenter := hloc y (hnear y (by
      change y - δ / 2 < y ∧ y < y + δ / 2
      constructor <;> linarith [hδ]))
    have hiff : (NthDiff n F).isDerivableAt y ↔
        (NthDiff n G).isDerivableAt y := by
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d, deriv_congr hd hcenter.1
          ⟨δ / 2, by positivity, fun z hz => (hloc z (hnear z hz)).1⟩ ?_⟩
        rcases hd.1 with ⟨η, hη, hdom⟩
        refine ⟨min η (δ / 2), lt_min hη (by positivity), ?_⟩
        intro z hz
        have hzη : z ∈ Nbhd y η := by
          rcases hz with ⟨hl, hr, hne⟩
          exact ⟨by linarith [min_le_left η (δ / 2)],
            by linarith [min_le_left η (δ / 2)], hne⟩
        have hzδ : z ∈ Nbho y (δ / 2) := by
          rcases hz with ⟨hl, hr, _⟩
          exact ⟨by linarith [min_le_right η (δ / 2)],
            by linarith [min_le_right η (δ / 2)]⟩
        exact (hloc z (hnear z hzδ)).2.mp ((hdom hzη).1.1.1)
      · rintro ⟨d, hd⟩
        refine ⟨d, deriv_congr hd hcenter.1.symm
          ⟨δ / 2, by positivity, fun z hz => (hloc z (hnear z hz)).1.symm⟩ ?_⟩
        rcases hd.1 with ⟨η, hη, hdom⟩
        refine ⟨min η (δ / 2), lt_min hη (by positivity), ?_⟩
        intro z hz
        have hzη : z ∈ Nbhd y η := by
          rcases hz with ⟨hl, hr, hne⟩
          exact ⟨by linarith [min_le_left η (δ / 2)],
            by linarith [min_le_left η (δ / 2)], hne⟩
        have hzδ : z ∈ Nbho y (δ / 2) := by
          rcases hz with ⟨hl, hr, _⟩
          exact ⟨by linarith [min_le_right η (δ / 2)],
            by linarith [min_le_right η (δ / 2)]⟩
        exact (hloc z (hnear z hzδ)).2.mpr ((hdom hzη).1.1.1)
    have hderiv {d : ℝ} (hd : Deriv (NthDiff n F) y d) :
        Deriv (NthDiff n G) y d := by
      apply deriv_congr hd hcenter.1
        ⟨δ / 2, by positivity, fun z hz => (hloc z (hnear z hz)).1⟩
      rcases hd.1 with ⟨η, hη, hdom⟩
      refine ⟨min η (δ / 2), lt_min hη (by positivity), ?_⟩
      intro z hz
      have hzη : z ∈ Nbhd y η := by
        rcases hz with ⟨hl, hr, hne⟩
        exact ⟨by linarith [min_le_left η (δ / 2)],
          by linarith [min_le_left η (δ / 2)], hne⟩
      have hzδ : z ∈ Nbho y (δ / 2) := by
        rcases hz with ⟨hl, hr, _⟩
        exact ⟨by linarith [min_le_right η (δ / 2)],
          by linarith [min_le_right η (δ / 2)]⟩
      exact (hloc z (hnear z hzδ)).2.mp ((hdom hzη).1.1.1)
    constructor
    · classical
      change (if h : (NthDiff n F).isDerivableAt y then Classical.choose h else 0) =
        (if h : (NthDiff n G).isDerivableAt y then Classical.choose h else 0)
      by_cases h : (NthDiff n F).isDerivableAt y
      · rw [dif_pos h, dif_pos (hiff.mp h)]
        exact FuncLimit.unique (hderiv (Classical.choose_spec h))
          (Classical.choose_spec (hiff.mp h))
      · rw [dif_neg h, dif_neg (fun hs => h (hiff.mpr hs))]
    · change (NthDiff n F).isDerivableAt y ↔ (NthDiff n G).isDerivableAt y
      exact hiff

/-- Higher derivatives are local, provided both functions are locally defined
    also at the center. -/
theorem local_congr
    (h : NthDeriv n F x d)
    (hmap : ∃ δ > 0, ∀ y ∈ Nbho x δ, F.map y = G.map y)
    (hFdom : ∃ δ > 0, Nbho x δ ⊆ F.domain)
    (hGdom : ∃ δ > 0, Nbho x δ ⊆ G.domain)
  : NthDeriv n G x d := by
  induction n generalizing d with
  | zero =>
    rcases hmap with ⟨δ, hδ, heq⟩
    rcases hGdom with ⟨η, hη, hG⟩
    have hxδ : x ∈ Nbho x δ := ⟨by linarith, by linarith⟩
    have hxη : x ∈ Nbho x η := ⟨by linarith, by linarith⟩
    exact ⟨(heq x hxδ).symm ▸ h.1, hG hxη⟩
  | succ n ih =>
    have hloc := nthDiff_local hmap hFdom hGdom n
    rcases hloc with ⟨δ, hδ, hloc⟩
    have hcenter := (hloc x ⟨by linarith, by linarith⟩).1
    rcases h.lower with ⟨e, he⟩
    refine ⟨⟨e, ih he⟩, ?_⟩
    apply deriv_congr h.deriv hcenter
      ⟨δ, hδ, fun y hy => (hloc y hy).1⟩
    rcases h.deriv.1 with ⟨η, hη, hdom⟩
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro y hy
    have hyδ : y ∈ Nbho x δ := by
      rcases hy with ⟨hl, hr, _⟩
      exact ⟨by linarith [min_le_left δ η], by linarith [min_le_left δ η]⟩
    have hyη : y ∈ Nbhd x η := by
      rcases hy with ⟨hl, hr, hn⟩
      exact ⟨by linarith [min_le_right δ η],
        by linarith [min_le_right δ η], hn⟩
    exact (hloc y hyδ).2.mp ((hdom hyη).1.1.1)

/-- Enlarging the domain to the total map preserves every higher derivative. -/
theorem total (h : NthDeriv n F x d) :
    NthDeriv n (_root_.total F.map) x d := by
  cases n with
  | zero => exact ⟨h.1, trivial⟩
  | succ n =>
    obtain ⟨e, he⟩ := h.lower_order (m := 1) (by omega)
    rcases he.deriv.1 with ⟨δ, hδ, hdom⟩
    apply local_congr h
    · exact ⟨1, zero_lt_one, fun _ _ => rfl⟩
    · refine ⟨δ, hδ, ?_⟩
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact (h.lower_order (m := 0) (by omega)).mem_domain
      · exact (hdom ⟨hy.1, hy.2, hyx⟩).1.1.1
    · exact ⟨1, zero_lt_one, fun _ _ => trivial⟩

/-- Restricting the total map to a local domain preserves the higher derivative. -/
theorem of_total
    (h : NthDeriv n (_root_.total F.map) x d)
    (hdom : ∃ δ > 0, Nbho x δ ⊆ F.domain) :
    NthDeriv n F x d := by
  apply local_congr h
  · exact ⟨1, zero_lt_one, fun _ _ => rfl⟩
  · exact ⟨1, zero_lt_one, fun _ _ => trivial⟩
  · exact hdom

end NthDeriv
