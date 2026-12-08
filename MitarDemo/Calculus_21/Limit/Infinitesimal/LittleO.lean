/-
    «Calculus_21».Limit.Infinitesimal.LittleO
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Bridge

/-! # Little-o at a finite point

The estimate definition deliberately remains meaningful at zeros of the scale.
The quotient-limit characterization requires an eventually nonzero scale.
-/

def EventuallyAt (a : ℝ) (P : ℝ → Prop) : Prop :=
  ∃ δ > 0, ∀ x ∈ Nbhd a δ, P x

def EventuallyNonzeroAt (a : ℝ) (g : ℝ → ℝ) : Prop :=
  EventuallyAt a (fun x => g x ≠ 0)

namespace EventuallyAt
variable {a : ℝ} {P Q : ℝ → Prop}

theorem of_forall (h : ∀ x, P x) : EventuallyAt a P :=
  ⟨1, zero_lt_one, fun x _ => h x⟩

theorem mono (h : EventuallyAt a P) (hpq : ∀ x, P x → Q x) : EventuallyAt a Q := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun x hx => hpq x (h x hx)⟩

theorem and (hp : EventuallyAt a P) (hq : EventuallyAt a Q) :
    EventuallyAt a (fun x => P x ∧ Q x) := by
  obtain ⟨δ, hδ, hp⟩ := hp
  obtain ⟨η, hη, hq⟩ := hq
  refine ⟨min δ η, lt_min hδ hη, fun x hx => ⟨hp x ?_, hq x ?_⟩⟩
  · have hm := min_le_left δ η
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩
  · have hm := min_le_right δ η
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], hx.2.2⟩

end EventuallyAt

def LittleOAt (a : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ ε > 0, EventuallyAt a (fun x => |f x| ≤ ε * |g x|)

namespace LittleOAt
variable {a : ℝ} {f g : ℝ → ℝ}

theorem zero (g : ℝ → ℝ) : LittleOAt a 0 g := by
  intro ε hε
  exact EventuallyAt.of_forall fun x => by
    simp only [Pi.zero_apply, abs_zero]
    positivity

theorem iff_limitExpr (hg : EventuallyNonzeroAt a g) :
    LittleOAt a f g ↔ lim a (f / g) = the 0 := by
  constructor
  · intro h
    apply FuncLimit.toFuncLimitExpr (dom := Iii)
    refine ⟨⟨1, zero_lt_one, Set.subset_univ _⟩, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hδspec⟩ := (h (ε / 2) (by positivity)).and hg
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have hs := hδspec x hx
    have habs : 0 < |g x| := abs_pos.mpr hs.2
    have hb : |f x / g x| ≤ ε / 2 := by
      rw [abs_div]
      exact (div_le_iff₀ habs).mpr hs.1
    apply (Nbho_abs _).mpr
    simpa only [Pi.div_apply, sub_zero] using lt_of_le_of_lt hb (by linarith)
  · intro h ε hε
    have hl := FuncLimit.fromFuncLimitExpr (dom := Iii)
      ⟨1, zero_lt_one, Set.subset_univ _⟩ h
    obtain ⟨δ, hδ, hs⟩ := hl.2 ε hε
    have he : EventuallyAt a (fun x => |f x / g x| < ε) :=
      ⟨δ, hδ, fun x hx => by
        simpa only [Pi.div_apply, sub_zero] using (Nbho_abs _).mp (hs x hx)⟩
    exact (he.and hg).mono fun x hx => by
      have habs : 0 < |g x| := abs_pos.mpr hx.2
      have hh := hx.1
      rw [abs_div] at hh
      exact le_of_lt ((div_lt_iff₀ habs).mp hh)

theorem toLimitExpr (h : LittleOAt a f g) (hg : EventuallyNonzeroAt a g) :
    lim a (f / g) = the 0 := (iff_limitExpr hg).mp h

theorem fromLimitExpr (hg : EventuallyNonzeroAt a g)
    (h : lim a (f / g) = the 0) : LittleOAt a f g := (iff_limitExpr hg).mpr h

theorem iff_limitExpr_eq (hg : EventuallyNonzeroAt a g)
  : LittleOAt a f g ↔ lim a (f / g) = the 0
:= iff_limitExpr hg

end LittleOAt
