/-
    «Calculus_21».Limit.Tactics.Princ
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal
import «Calculus_21».Limit.Tactics.Congr
import «Calculus_21».Limit.Tactics.Cont


namespace Calculus_21

inductive LimitSide
| both
| left
| right

def RFunction.isHigherInfinitesimalOn (g p : RFunction) (x₀ : ℝ) : LimitSide → Prop
| .both  => g.isHigherInfinitesimalOf p x₀
| .left  => g.isHigherLeftInfinitesimalOf p x₀
| .right => g.isHigherRightInfinitesimalOf p x₀

def AllHigherInfinitesimalOn (side : LimitSide) (x₀ : ℝ) (p : RFunction) : List RFunction → Prop
| .nil    => True
| g :: os => g.isHigherInfinitesimalOn p x₀ side ∧ AllHigherInfinitesimalOn side x₀ p os

/-! ### Limit Side & Unified Infinitesimal Predicates -/

@[reducible] noncomputable
def LimitSide.rLim (side : LimitSide) (x₀ : ℝ) (f : RFunction) :=
  match side with
  | .both  => lim x₀ f
  | .left  => lim₋ x₀ f
  | .right => lim₊ x₀ f

@[reducible] noncomputable
def LimitSide.exprLim (side : LimitSide) (x₀ : ℝ) (E : AsymptoticExpr x₀) :=
  match side with
  | .both  => lim x₀ E
  | .left  => lim₋ x₀ E
  | .right => lim₊ x₀ E

/-! ### `AutoPrinc` Typeclass -/

section
variable (side : LimitSide) {x₀ : ℝ} (f : AsymptoticExpr x₀)
  (p : outParam RFunction) (os : outParam (List RFunction))

class AutoPrinc where
  equiv : AllHigherInfinitesimalOn side x₀ p os →
    ∀ 𝕗 ∈ f.sem, side.rLim x₀ (𝕗 / p) = the 1

end

section
variable {side : LimitSide} {x₀ : ℝ} {A B : AsymptoticExpr x₀}
variable {f g p₁ p₂ : RFunction} {os₁ os₂ : List RFunction}

instance princ_base
  : AutoPrinc side (x₀ := x₀) (.principal f) f []
:= sorry

instance princ_neg [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (-A) (fun x ↦ - p₁ x) os₁
:= sorry

instance princ_smul {k : ℝ} [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (k • A) (fun x ↦ ↑k * p₁ x) os₁
:= sorry

instance princ_add_o [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (A + AsymptoticExpr.o g) p₁ (g :: os₁)
:= sorry

instance princ_sub_o [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (A - AsymptoticExpr.o g) p₁ (g :: os₁)
:= sorry

instance princ_o_add [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (AsymptoticExpr.o g + A) p₁ (g :: os₁)
:= sorry

instance princ_o_sub [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (AsymptoticExpr.o g - A) (fun x ↦ - p₁ x) (g :: os₁)
:= sorry

instance princ_add_o1 [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (A + AsymptoticExpr.o1) p₁ (Const 1 :: os₁)
:= sorry

instance princ_sub_o1 [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (A - AsymptoticExpr.o1) p₁ (Const 1 :: os₁)
:= sorry

instance princ_o1_add [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (AsymptoticExpr.o1 + A) p₁ (Const 1 :: os₁)
:= sorry

instance princ_o1_sub [AutoPrinc side A p₁ os₁]
  : AutoPrinc side (AsymptoticExpr.o1 - A) (fun x ↦ - p₁ x) (Const 1 :: os₁)
:= sorry

instance (priority := low) princ_add
    [AutoPrinc side A p₁ os₁] [AutoPrinc side B p₂ os₂]
  : AutoPrinc side (A + B) (fun x ↦ p₁ x + p₂ x) (os₁ ++ os₂)
:= sorry

instance (priority := low) princ_sub
    [AutoPrinc side A p₁ os₁] [AutoPrinc side B p₂ os₂]
  : AutoPrinc side (A - B) (fun x ↦ p₁ x - p₂ x) (os₁ ++ os₂)
:= sorry

end

section
variable {side : LimitSide} {x₀ : ℝ} {A B : AsymptoticExpr x₀} {f' g' : RFunction}
  {p₁ p₂ : RFunction} {os₁ os₂ : List RFunction}

/-- Substitute the numerator `A` with its principal part `f'` by lifting
`FuncLimitExprRule.equiv_subst` over all representatives `𝕗 ∈ A.sem`. -/
lemma princ_subst_num
    (h_equiv : ∀ 𝕗 ∈ A.sem, side.rLim x₀ (𝕗 / f') = the 1)
  : side.exprLim x₀ (A / B) = side.exprLim x₀ (.principal f' / B)
:= sorry

/-- Substitute the denominator `B` with its principal part `g'` by lifting
`FuncLimitExprRule.equiv_subst'` over all representatives `𝕘 ∈ B.sem`. -/
lemma princ_subst_den
    (h_equiv : ∀ 𝕘 ∈ B.sem, side.rLim x₀ (𝕘 / g') = the 1)
  : side.exprLim x₀ (A / B) = side.exprLim x₀ (A / .principal g')
:= sorry

lemma princ_div_princ
  : side.exprLim x₀ ((.principal f' : AsymptoticExpr x₀) / .principal g')
    = side.rLim x₀ (fun x ↦ f' x / g' x)
:= sorry

lemma autoPrinc_both
    [AutoPrinc .both A p₁ os₁] [AutoPrinc .both B p₂ os₂]
    (h_cond : AllHigherInfinitesimalOn .both x₀ p₁ os₁ ∧
              AllHigherInfinitesimalOn .both x₀ p₂ os₂)
  : lim x₀ (A / B) = lim x₀ (fun x ↦ p₁ x / p₂ x)
:= sorry

lemma autoPrinc_left
    [AutoPrinc .left A p₁ os₁] [AutoPrinc .left B p₂ os₂]
    (h_cond : AllHigherInfinitesimalOn .left x₀ p₁ os₁ ∧
              AllHigherInfinitesimalOn .left x₀ p₂ os₂)
  : lim₋ x₀ (A / B) = lim₋ x₀ (fun x ↦ p₁ x / p₂ x)
:= sorry

lemma autoPrinc_right
    [AutoPrinc .right A p₁ os₁] [AutoPrinc .right B p₂ os₂]
    (h_cond : AllHigherInfinitesimalOn .right x₀ p₁ os₁ ∧
              AllHigherInfinitesimalOn .right x₀ p₂ os₂)
  : lim₊ x₀ (A / B) = lim₊ x₀ (fun x ↦ p₁ x / p₂ x)
:= sorry

end
/-- Discharge higher-order infinitesimal side conditions for `lim_princ`. -/
macro "auto_princ_side_condition" : tactic => `(tactic|
  focus
    simp only [
      AllHigherInfinitesimalOn,
      RFunction.isHigherInfinitesimalOn,
      List.nil_append,
      List.cons_append
    ]
    repeat any_goals apply And.intro
    all_goals try solve
    | trivial
    | dsimp only [
        RFunction.isHigherInfinitesimalOf,
        RFunction.isHigherLeftInfinitesimalOf,
        RFunction.isHigherRightInfinitesimalOf,
        RFunction.isInfinitesimalAt,
        RFunction.isLeftInfinitesimalAt,
        RFunction.isRightInfinitesimalAt
      ]
      repeat any_goals apply And.intro;
      first | lim_cont | auto_side_condition
)

/-- **Principal Part Reduction for Fraction Limits**

    __Usage__ `lim_princ`

    - Only used for limit expressions of fractions involving asymptotic terms,
      including
      - `FuncLimitExpr` (`lim x₀ (A / B)`)
      - `LeftLimitExpr` (`lim₋ x₀ (A / B)`)
      - `RightLimitExpr` (`lim₊ x₀ (A / B)`)

    - `lim_princ` computes the principal parts of the numerator and denominator
      as single functions `p₁` and `p₂` (extended directly by the `AutoPrinc`
      instances), collects the little-o functions `os`, discharges the side
      conditions that every function in `os` is a higher-order infinitesimal
      of the principal part, and rewrites the limit to the ratio of principal
      parts.
-/
macro "lim_princ" : tactic => `(tactic| focus
  intros
  simp (discharger := auto_princ_side_condition) only [
    autoPrinc_both,
    autoPrinc_left,
    autoPrinc_right
  ]
  try lim_congr 1; auto_solver
)

end Calculus_21


section
open Calculus_21

example (f₁ f₂ g : RFunction)
  : asy_at 0 =>
    lim 0 ((princ f₁ + princ f₂) / princ g) = lim 0 (fun x ↦ (f₁ x + f₂ x) / g x)
:= by lim_princ

example (f₁ f₂ g₁ g₂ : RFunction)
    (h₁ : g₁.isHigherInfinitesimalOf f₁ 0)
    (h₂ : g₂.isHigherInfinitesimalOf f₂ 0)
  : (asy_at 0 => lim 0 ((princ f₁ + o(g₁)) / (princ f₂ - o(g₂))))
    = lim 0 (fun x ↦ f₁ x / f₂ x)
:= by lim_princ

example (f₁ f₂ g₁ g₂ h : RFunction)
    (h₁ : g₁.isHigherInfinitesimalOf (fun x ↦ f₁ x - f₂ x) 0)
    (h₂ : g₂.isHigherInfinitesimalOf (fun x ↦ f₁ x - f₂ x) 0)
  : (asy_at 0 => lim 0 ((princ f₁ - princ f₂ + o(g₁) - o(g₂)) / princ h))
    = lim 0 (fun x ↦ (f₁ x - f₂ x) / h x)
:= by lim_princ

end
