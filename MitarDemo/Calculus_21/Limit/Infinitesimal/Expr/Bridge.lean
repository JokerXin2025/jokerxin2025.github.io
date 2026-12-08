/-
    «Calculus_21».Limit.Infinitesimal.Expr.Bridge
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.Expr.Rules
import «Calculus_21».Limit.Infinitesimal.Higher

namespace PrincipalExpr
variable {a : ℝ} {f g : ℝ → ℝ}

theorem o_iff_limit (hg : EventuallyNonzeroAt a g) :
    PrincipalExpr a f =. oExpr a g ↔ lim a (f / g) = the 0 :=
  o_spec.trans (LittleOAt.iff_limitExpr hg)

theorem o_iff_limit_eq (hg : EventuallyNonzeroAt a g) :
    PrincipalExpr a f =. oExpr a g ↔ lim a (f / g) = the 0 :=
  o_iff_limit hg

theorem toLimitExpr (h : PrincipalExpr a f =. oExpr a g)
    (hg : EventuallyNonzeroAt a g) :
    lim a (f / g) = the 0 := (o_iff_limit hg).mp h

theorem fromLimitExpr (hg : EventuallyNonzeroAt a g) (h : lim a (f / g) = the 0) :
    PrincipalExpr a f =. oExpr a g := (o_iff_limit hg).mpr h

theorem O_iff_div_eventuallyBounded (hg : EventuallyNonzeroAt a g)
  : PrincipalExpr a f =. OExpr a g ↔ EventuallyBoundedAt a (f / g)
:= O_spec.trans (BigOAt.iff_div_eventuallyBounded hg)

end PrincipalExpr

namespace LittleOAt
variable {a : ℝ} {f g : ℝ → ℝ}

theorem toInfinitesimal (h : LittleOAt a f g) (hg : lim a g = the 0) :
    isInfinitesimal (total f) a := by
  have hg' := FuncLimit.fromFuncLimitExpr (dom := Iii)
    ⟨1, zero_lt_one, Set.subset_univ _⟩ hg
  obtain ⟨η, hη, hηspec⟩ := hg'.2 1 zero_lt_one
  have hb : EventuallyAt a (fun x => |g x| < 1) :=
    ⟨η, hη, fun x hx => by simpa using (Nbho_abs _).mp (hηspec x hx)⟩
  refine ⟨⟨1, zero_lt_one, Set.subset_univ _⟩, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hs⟩ := (h (ε / 2) (by positivity)).and hb
  refine ⟨δ, hδ, fun x hx => (Nbho_abs _).mpr ?_⟩
  have hh := hs x hx
  change |f x - 0| < ε
  rw [sub_zero]
  nlinarith [hh.1, hh.2]

end LittleOAt

namespace isHigherInfinitesimal
variable {a : ℝ} {F G : RFunction}

theorem toPrincipalExpr (h : isHigherInfinitesimal F G a) :
    PrincipalExpr a F.map =. oExpr a G.map := by
  obtain ⟨δ, hδ, hdom⟩ := h.2.2.1
  have hnz : EventuallyNonzeroAt a G.map :=
    ⟨δ, hδ, fun x hx => (hdom hx).2⟩
  exact PrincipalExpr.fromLimitExpr hnz (FuncLimit.toFuncLimitExpr h.2.2)

theorem fromPrincipalExpr
    (hF : EventuallyAt a (fun x => x ∈ F.domain))
    (hG : EventuallyAt a (fun x => x ∈ G.domain))
    (hg0 : lim a G.map = the 0)
    (hgnz : EventuallyNonzeroAt a G.map)
    (h : PrincipalExpr a F.map =. oExpr a G.map) :
      isHigherInfinitesimal F G a := by
  have ho := PrincipalExpr.o_spec.mp h
  have hf0 := FuncLimit.toFuncLimitExpr (ho.toInfinitesimal hg0)
  refine ⟨FuncLimit.fromFuncLimitExpr hF hf0,
    FuncLimit.fromFuncLimitExpr hG hg0, ?_⟩
  apply FuncLimit.fromFuncLimitExpr (dom := (F / G).domain)
  · obtain ⟨δ, hδ, hs⟩ := (hF.and hG).and hgnz
    exact ⟨δ, hδ, hs⟩
  · exact ho.toLimitExpr hgnz

theorem total_iff {f g : ℝ → ℝ}
    (hg0 : lim a g = the 0) (hgnz : EventuallyNonzeroAt a g) :
    isHigherInfinitesimal (total f) (total g) a ↔
      PrincipalExpr a f =. oExpr a g :=
  ⟨toPrincipalExpr, fromPrincipalExpr (F := total f) (G := total g)
    (EventuallyAt.of_forall fun _ => trivial)
    (EventuallyAt.of_forall fun _ => trivial) hg0 hgnz⟩

end isHigherInfinitesimal
