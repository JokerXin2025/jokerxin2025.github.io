/-
    «Calculus_21».Derivative.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs


#page sub title "Definitions of Derivative"

namespace Calculus_21

noncomputable section
variable (f : RFunction) (x₀ : ℝ)

def DerivExpr : LimitValue :=
  lim x₀ (fun x ↦ (f x - f x₀) / (x - x₀))

decl_info DerivExpr {
  templates := [
    "common" =>
      template% ${ r"\left(" body(0,1) r"\right)'\bigg|_{" binder(0,1) r"=" arg(1) r"}" }$
    "Leibniz" =>
      template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
      r"\right)\bigg|_{" binder(0,1) r"=" arg(1) r"}" }$
  ]
}

def LeftDerivExpr : LimitValue :=
  lim₋ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))

def RightDerivExpr : LimitValue :=
  lim₊ x₀ (fun x ↦ (f x - f x₀) / (x - x₀))

notation "D"  => DerivExpr
notation "D₋" => LeftDerivExpr
notation "D₊" => RightDerivExpr

end


section
variable {f : RFunction} {x₀ : ℝ}

theorem LeftDerivExprRule.fromDerivExpr
  : D₋ f x₀ =? D f x₀
:= sorry

theorem RightDerivExprRule.fromDerivExpr
  : D₊ f x₀ =? D f x₀
:= sorry

theorem DerivExpr.toCont
  : (∃ D₁, D f x₀ = the D₁) → lim x₀ f = ↑(f x₀)
:= sorry

theorem LeftDerivExpr.toCont
  : (∃ D₁, D₋ f x₀ = the D₁) → lim₋ x₀ f = ↑(f x₀)
:= sorry

theorem RightDerivExpr.toCont
  : (∃ D₁, D₊ f x₀ = the D₁) → lim₊ x₀ f = ↑(f x₀)
:= sorry

end


namespace RFunction
variable (f : RFunction) (x₀ : ℝ) (S : Set ℝ)

def isDerivableAt : Prop :=
  match D f x₀ with
  | the _ => True
  | _     => False

def isDerivableIn : Prop :=
  ∀ x ∈ S, f.isDerivableAt x

def isDerivable : Prop :=
  ∀ x ∈ f.domain, f.isDerivableAt x

def isLeftDerivableAt : Prop :=
  match D₋ f x₀ with
  | the _ => True
  | _     => False

def isRightDerivableAt : Prop :=
  match D₊ f x₀ with
  | the _ => True
  | _     => False

open Classical in
/-- RFunction `f`'s derivative function. -/
noncomputable def diff : RFunction := fun x₀ ↦
  match D f x₀ with
  | the D₁ => ↑D₁
  | _      => undef

decl_info diff {
  templates := [
    "common" =>
      template% ${ r"\left(" body(0,1) r"\right)'" }$
    "Leibniz" =>
      template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
      r"\right)" }$
  ]
}

lemma diff_pe
  : D f x₀ =. ↑(f.diff x₀)
:= sorry

end RFunction

end Calculus_21
