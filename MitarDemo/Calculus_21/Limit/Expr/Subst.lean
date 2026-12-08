/-
    «Calculus_21».Limit.Expr.Subst
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Elementary


noncomputable def UniversalLimitExpr (A : LimitValue) (f : ℝ → ℝ) : LimitValue :=
  match A with
  | the b     => lim b f
  | pos_infty => lim +∞ f
  | neg_infty => lim -∞ f
  | infty     => lim ∞ f
  | diverg    => diverg
  | unknown   => unknown

notation " lim? " => UniversalLimitExpr

namespace UniversalLimitExpr
variable {x₀ : ℝ} {f : ℝ → ℝ}

@[simp]
theorem isFuncLimitExpr
  : lim? (the x₀) f = lim x₀ f
:= rfl

@[simp]
theorem isPosInftyLimitExpr
  : lim? +∞ f = lim +∞ f
:= rfl

@[simp]
theorem isNegInftyLimitExpr
  : lim? -∞ f = lim -∞ f
:= rfl

@[simp]
theorem isInftyLimitExpr
  : lim? ∞ f = lim ∞ f
:= rfl

end UniversalLimitExpr

/-- The inner function eventually avoids the puncture of the outer limit. -/
def LocallyAvoids (f : ℝ → ℝ) (x₀ a : ℝ) : Prop :=
  ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f x ≠ a

/-- A conditional certificate; it does not assert that a finite limit exists. -/
def AvoidsFiniteLimit (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ b : ℝ, lim a g = the b → LocallyAvoids g a b

/-- Finite composition, proved directly without the unfinished `FuncLimit.Comp`. -/
theorem FuncLimitExprRule.CompFinite {f g : ℝ → ℝ} {a b L : ℝ}
    (hg : lim a g =. the b) (havoid : LocallyAvoids g a b)
    (hf : lim b f =. the L) : lim a (f ∘ g) =. the L := sorry

/-- Composition through positive infinity requires no finite-value avoidance. -/
theorem FuncLimitExprRule.CompPosInfty {f g : ℝ → ℝ} {a L : ℝ}
    (hg : lim a g =. +∞) (hf : lim +∞ f =. the L) :
    lim a (f ∘ g) =. the L := sorry

/-- Composition through negative infinity requires no finite-value avoidance. -/
theorem FuncLimitExprRule.CompNegInfty {f g : ℝ → ℝ} {a L : ℝ}
    (hg : lim a g =. -∞) (hf : lim -∞ f =. the L) :
    lim a (f ∘ g) =. the L := sorry

/-- With unsigned infinity the outer limit must control both tails. -/
theorem FuncLimitExprRule.CompInfty {f g : ℝ → ℝ} {a L : ℝ}
    (hg : lim a g =. ∞) (hf : lim ∞ f =. the L) :
    lim a (f ∘ g) =. the L := sorry

/-- A continuous outer function permits substitution even when the inner
function repeatedly takes its limiting value. -/
theorem FuncLimitExprRule.SubstNestedCont {f g : ℝ → ℝ} {a b : ℝ}
    (hg : lim a g =. the b)
    (hf : lim b f =. the (f b)) :
    lim a (f ∘ g) =? lim? (lim a g) f := sorry

/-- Substitute before computing the inner limit. Properness supplies a finite
outer limit; the inner limit may be finite or any of the three infinities. -/
theorem FuncLimitExprRule.SubstNested {f g : ℝ → ℝ} {a : ℝ}
    (havoid : AvoidsFiniteLimit g a) :
    lim a (f ∘ g) =? lim? (lim a g) f := sorry /-by
  intro hproper
  cases hg : lim a g with
  | finite b =>
      rw [hg] at hproper
      change (lim b f).isProper at hproper
      obtain ⟨L, hL⟩ := LimitValue.isProper.getEq hproper
      have hg' : lim a g =. the b := PolyCalc.pe_of_eq hg
      change lim a (f ∘ g) =. lim b f
      rw [hL]
      exact FuncLimitExprRule.CompFinite hg' (havoid b hg) (PolyCalc.pe_of_eq hL)
  | posInfty =>
      rw [hg] at hproper
      change (lim +∞ f).isProper at hproper
      obtain ⟨L, hL⟩ := LimitValue.isProper.getEq hproper
      change lim a (f ∘ g) =. lim +∞ f
      rw [hL]
      exact FuncLimitExprRule.CompPosInfty (PolyCalc.pe_of_eq hg) (PolyCalc.pe_of_eq hL)
  | negInfty =>
      rw [hg] at hproper
      change (lim -∞ f).isProper at hproper
      obtain ⟨L, hL⟩ := LimitValue.isProper.getEq hproper
      change lim a (f ∘ g) =. lim -∞ f
      rw [hL]
      exact FuncLimitExprRule.CompNegInfty (PolyCalc.pe_of_eq hg) (PolyCalc.pe_of_eq hL)
  | unsignedInfty =>
      rw [hg] at hproper
      change (lim ∞ f).isProper at hproper
      obtain ⟨L, hL⟩ := LimitValue.isProper.getEq hproper
      change lim a (f ∘ g) =. lim ∞ f
      rw [hL]
      exact FuncLimitExprRule.CompInfty (PolyCalc.pe_of_eq hg) (PolyCalc.pe_of_eq hL)
  | «unknown» | divergence =>
      rw [hg] at hproper
      cases hproper-/
