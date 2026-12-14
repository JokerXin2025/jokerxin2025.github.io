/-
    «Calculus_21».Derivative.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Continuity.Defs

#page title { Derivative }

namespace Calculus_21

#page sub title { Definitions }

noncomputable section
variable (f : RFunction)

/-- The derivative of RFunction `f` at `x₀`. -/
def DerivExpr : ℝ → LimitValue :=
  fun x₀ ↦ lim x₀ (fun x ↦ (f x - f x₀) / (↑'x - ↑'x₀))

decl_info DerivExpr {
  names := [ zh => "导数（表达式）" ; en => "derivative (expression)" ],
  templates := [
    "lam.common" =>
      template% ${ r"\left(" body!(0,1) r"\right)'\bigg|_{" binder(0,1) r"="
      arg(1) r"}" }$
    "common" =>
      template% ${ r"\left(" arg!(0) r"\right)'\bigg|_{" arg!(1) r"}" }$
    "lam.Leibniz" =>
      template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
      r"\right)\bigg|_{" binder(0,1) r"=" arg(1) r"}" }$
  ]
}

/-- The left-derivative of RFunction `f` at `x₀`. -/
def LeftDerivExpr : ℝ → LimitValue :=
  fun x₀ ↦ lim x₀⁻ (fun x ↦ (f x - f x₀) / (↑'x - ↑'x₀))

decl_info LeftDerivExpr {
  templates := [
    "lam.common" =>
      template% ${ r"\left(" body!(0,1) r"\right)'\bigg|_{" binder(0,1) r"="
      arg(1) r"^-}" }$
    "common" =>
      template% ${ r"\left(" arg!(0) r"\right)'\bigg|_{" arg(1) r"^-}" }$
    "lam.Leibniz" =>
      template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
      r"\right)\bigg|_{" binder(0,1) r"=" arg(1) r"^-}" }$
  ]
}

/-- The right-derivative of RFunction `f` at `x₀`. -/
def RightDerivExpr : ℝ → LimitValue :=
  fun x₀ ↦ lim x₀⁺ (fun x ↦ (f x - f x₀) / (↑'x - ↑'x₀))

decl_info RightDerivExpr {
  templates := [
    "lam.common" =>
      template% ${ r"\left(" body!(0,1) r"\right)'\bigg|_{" binder(0,1) r"="
      arg(1) r"^+}" }$
    "common" =>
      template% ${ r"\left(" arg!(0) r"\right)'\bigg|_{" arg(1) r"^+}" }$
    "lam.Leibniz" =>
      template% ${ r"\dfrac{\mathrm d}{\mathrm d" binder(0,1) r"}\left(" body(0,1)
      r"\right)\bigg|_{" binder(0,1) r"=" arg(1) r"^+}" }$
  ]
}

notation "D"  => DerivExpr
notation "D₋" => LeftDerivExpr
notation "D₊" => RightDerivExpr

end

namespace RFunction
variable (f : RFunction) (x₀ : ℝ)

def isDerivableAt : Prop :=
  match D f x₀ with
  | the _ => True
  | _     => False

def isDerivableOn (S : Set ℝ) : Prop :=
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

/-- RFunction `f`'s derivative function. -/
noncomputable def diff : RFunction := fun x ↦
  match D f x with
  | the D₁ => ↑'D₁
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
  : D f x₀ =. f.diff x₀
:= sorry

end RFunction

section
variable {f : RFunction} {x₀ : ℝ}

theorem left_deriv_of_deriv
  : D₋ f x₀ =? D f x₀
:= sorry

theorem right_deriv_of_deriv
  : D₊ f x₀ =? D f x₀
:= sorry

#page theorem isContinuousAt_of_deriv {L : ℝ}
  : D f x₀ = the L → f.isContinuousAt x₀
:= sorry

theorem isLeftContinuousAt_of_left_deriv {L : ℝ}
  : D₋ f x₀ = the L → f.isLeftContinuousAt x₀
:= sorry

theorem isRightContinuousAt_of_right_deriv {L : ℝ}
  : D₊ f x₀ = the L → f.isRightContinuousAt x₀
:= sorry

end

end Calculus_21
