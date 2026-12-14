/-
    «Calculus_21».Limit.Tactics.Princ
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal


namespace Calculus_21

private abbrev RFunctions := List RFunction

abbrev RFunctions.areHigherInfinitesimalsOf (p : RFunction) (𝕒 : LimitPosition) : RFunctions → Prop
| .nil    => True
| g :: os => g.isHigherInfinitesimalOf p 𝕒 ∧ areHigherInfinitesimalsOf p 𝕒 os

section
variable {𝕒 : LimitPosition} (f : AsymptoticExpr 𝕒)

class AutoPrinc (p : outParam RFunction) (os : outParam RFunctions) where
  equiv : os.areHigherInfinitesimalsOf p 𝕒 → lim 𝕒 (f / p) = the 1

end

section
variable {𝕒 : LimitPosition} {A B : AsymptoticExpr 𝕒}
variable {f g p₁ p₂ : RFunction} {os₁ os₂ : RFunctions}

instance
  : AutoPrinc (𝕒 := 𝕒) (.principal f) f []
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (-A) (fun x ↦ - p₁ x) os₁
:= sorry

instance {k : ℝ} [AutoPrinc A p₁ os₁]
  : AutoPrinc (k • A) (fun x ↦ ↑k * p₁ x) os₁
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (A + AsymptoticExpr.o g) p₁ (g :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (A - AsymptoticExpr.o g) p₁ (g :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (AsymptoticExpr.o g + A) p₁ (g :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (AsymptoticExpr.o g - A) (fun x ↦ - p₁ x) (g :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (A + AsymptoticExpr.o1) p₁ (Const 1 :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (A - AsymptoticExpr.o1) p₁ (Const 1 :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (AsymptoticExpr.o1 + A) p₁ (Const 1 :: os₁)
:= sorry

instance [AutoPrinc A p₁ os₁]
  : AutoPrinc (AsymptoticExpr.o1 - A) (fun x ↦ - p₁ x) (Const 1 :: os₁)
:= sorry

instance (priority := low) [AutoPrinc A p₁ os₁] [AutoPrinc B p₂ os₂]
  : AutoPrinc (A + B) (fun x ↦ p₁ x + p₂ x) (os₁ ++ os₂)
:= sorry

instance (priority := low) [AutoPrinc A p₁ os₁] [AutoPrinc B p₂ os₂]
  : AutoPrinc (A - B) (fun x ↦ p₁ x - p₂ x) (os₁ ++ os₂)
:= sorry

lemma autoPrinc
    [AutoPrinc A p₁ os₁] [AutoPrinc B p₂ os₂]
    (h₁ : os₁.areHigherInfinitesimalsOf p₁ 𝕒)
    (h₂ : os₂.areHigherInfinitesimalsOf p₂ 𝕒)
  : lim 𝕒 (A / B) = lim 𝕒 (fun x ↦ p₁ x / p₂ x)
:= sorry

end

macro "lim_princ_discharger" : tactic => `(tactic| focus
  all_goals try simp only [List.nil_append, List.append_nil, List.cons_append]
  all_goals try auto_side_condition
)

/-- **Principal Part Reduction for Fraction Limits**

    __Usage__ `lim_princ`
-/
macro "lim_princ" : tactic => `(tactic| focus
  intros
  simp (discharger := lim_princ_discharger) only [autoPrinc]
  -- try lim_congr 1; auto_solver
  all_goals auto_solver
)

end Calculus_21


section
open Calculus_21

example (f₁ f₂ g : RFunction)
  : asy_at 0 =>
      lim 0 ((princ f₁ + princ f₂) / princ g)
      = lim 0 (fun x ↦ (f₁ x + f₂ x) / g x)
:= by lim_princ

example (f₁ f₂ g₁ g₂ : RFunction)
    (h₁ : g₁.isHigherInfinitesimalOf f₁ 0)
    (h₂ : g₂.isHigherInfinitesimalOf f₂ 0)
  : asy_at 0 =>
      lim 0 ((princ f₁ + o(g₁)) / (princ f₂ - o(g₂)))
      = lim 0 (fun x ↦ f₁ x / f₂ x)
:= by lim_princ

example (f₁ f₂ g₁ g₂ h : RFunction)
    (h₁ : g₁.isHigherInfinitesimalOf (fun x ↦ f₁ x - f₂ x) 0)
    (h₂ : g₂.isHigherInfinitesimalOf (fun x ↦ f₁ x - f₂ x) 0)
  : asy_at 0 =>
      lim 0 ((princ f₁ - princ f₂ + o(g₁) - o(g₂)) / princ h)
      = lim 0 (fun x ↦ (f₁ x - f₂ x) / h x)
:= by lim_princ

end
