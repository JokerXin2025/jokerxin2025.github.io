/-
    «Calculus_21».Derivative.Expr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Rules
import «Calculus_21».Derivative.Defs


noncomputable def DerivExpr (f : ℝ → ℝ) (x₀ : ℝ) : LimitValue :=
  lim x₀ fun x ↦ (f x - f x₀) / (x - x₀)

decl_info DerivExpr {
  -- name := "Derivative Expression",
  templates := [{
    label := "common", content :=
    template% ${ r"\left(" body(0,1) r"\right)'\bigg|_{" binder(0,1) r"=" arg(1) r"}" }$
  }, {
    label := "Leibniz", content :=
    template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
    r"\right)\bigg|_{" binder(0,1) r"=" arg(1) r"}" }$
  }]
}

noncomputable def LeftDerivExpr (f : ℝ → ℝ) (x₀ : ℝ) : LimitValue :=
  lim₋ x₀ fun x ↦ (f x - f x₀) / (x - x₀)

decl_info LeftDerivExpr {
  -- name := "Left Derivative Expression",
}

noncomputable def RightDerivExpr (f : ℝ → ℝ) (x₀ : ℝ) : LimitValue :=
  lim₊ x₀ fun x ↦ (f x - f x₀) / (x - x₀)

decl_info RightDerivExpr {
  -- name := "Right Derivative Expression",
}

notation "D"  => DerivExpr
notation "D₋" => LeftDerivExpr
notation "D₊" => RightDerivExpr


section
variable {x₀ D₁ : ℝ} {f : ℝ → ℝ}

/-
lemma DerivExpr.mem_domain (h : D f x₀ = the D₁) : x₀ ∈ Df := by
  by_contra h₀
  simp only [DerivExpr, dif_neg h₀] at h
  cases h

lemma LeftDerivExpr.mem_domain (h : D₋ f x₀ = the D₁) : x₀ ∈ Df := by
  by_contra h₀
  simp only [LeftDerivExpr, dif_neg h₀] at h
  cases h

lemma RightDerivExpr.mem_domain (h : D₊ f x₀ = the D₁) : x₀ ∈ Df := by
  by_contra h₀
  simp only [RightDerivExpr, dif_neg h₀] at h
  cases h
-/

/-
theorem Deriv.toDerivExpr {h₀ : x₀ ∈ Df}
  : Deriv f ⟨x₀, h₀⟩ D₁ → D f x₀ = the D₁
:= by
  simpa only [DerivExpr, dif_pos h₀, Deriv] using
    (FuncLimit.toExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

theorem Deriv.fromDerivExpr {h₀ : x₀ ∈ Df}
  : D f x₀ = the D₁ → Deriv f ⟨x₀, h₀⟩ D₁
:= by
  simpa only [DerivExpr, dif_pos h₀, Deriv] using
    (FuncLimit.fromExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

theorem LeftDeriv.toLeftDerivExpr {h₀ : x₀ ∈ Df}
  : LeftDeriv f ⟨x₀, h₀⟩ D₁ → D₋ f x₀ = the D₁
:= by
  simpa only [LeftDerivExpr, dif_pos h₀, LeftDeriv] using
    (LeftLimit.toExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

theorem LeftDeriv.fromLeftDerivExpr {h₀ : x₀ ∈ Df}
  : D₋ f x₀ = the D₁ → LeftDeriv f ⟨x₀, h₀⟩ D₁
:= by
  simpa only [LeftDerivExpr, dif_pos h₀, LeftDeriv] using
    (LeftLimit.fromExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

theorem RightDeriv.toRightDerivExpr {h₀ : x₀ ∈ Df}
  : RightDeriv f ⟨x₀, h₀⟩ D₁ → D₊ f x₀ = the D₁
:= by
  simpa only [RightDerivExpr, dif_pos h₀, RightDeriv] using
    (RightLimit.toExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

theorem RightDeriv.fromRightDerivExpr {h₀ : x₀ ∈ Df}
  : D₊ f x₀ = the D₁ → RightDeriv f ⟨x₀, h₀⟩ D₁
:= by
  simpa only [RightDerivExpr, dif_pos h₀, RightDeriv] using
    (RightLimit.fromExpr (f := (fun x ↦ (f ⟨x, x.property.1⟩ - f ⟨x₀, h₀⟩) /
      ((x : ℝ) - x₀) : RFunction (Df ∩ {x | x ≠ x₀}))) (x₀ := x₀) (L := D₁))

/-
theorem DerivExpr.toLeft
  : D₋ f x₀ =? D f x₀
:= sorry

theorem DerivExpr.toRight
  : D₊ f x₀ =? D f x₀
:= sorry

theorem DerivExpr.toCont {h₀ : x₀ ∈ Df}
  : (∃ D₁, D f x₀ = the D₁) → lim x₀ f = the (f ⟨x₀, h₀⟩)
:= sorry

theorem LeftDerivExpr.toCont {h₀ : x₀ ∈ Df}
  : (∃ D₁, D₋ f x₀ = the D₁) → lim₋ x₀ f = the (f ⟨x₀, h₀⟩)
:= sorry

theorem RightDerivExpr.toCont {h₀ : x₀ ∈ Df}
  : (∃ D₁, D₊ f x₀ = the D₁) → lim₊ x₀ f = the (f ⟨x₀, h₀⟩)
:= sorry
-/
-/

end


macro_rules
| `(tactic| use_expr) => `(tactic|
  first
  | refine Deriv.fromDerivExpr ?expr
  | refine LeftDeriv.fromLeftDerivExpr ?expr
  | refine RightDeriv.fromRightDerivExpr ?expr
)
