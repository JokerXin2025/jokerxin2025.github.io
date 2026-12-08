/-
    «Calculus_21».Integral.PrimitiveExpr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.PrimitiveExpr.GCongr

namespace PrimitiveExprRule
variable {C k : ℝ} {f g f' g' : ℝ → ℝ}

theorem addC
  : prim f =. prim (f · + C)
:= sorry

theorem smul
  : ∫ (k • f) =. k • ∫ f
:= sorry

theorem add
  : ∫ (f + g) =. ∫ f + ∫ g
:= sorry

theorem neg
  : ∫ (-f) =. - ∫ f
:= sorry

theorem sub
  : ∫ (f - g) =. ∫ f - ∫ g
:= sorry

theorem byParts
    (h_f : ∫ f' =. prim f) (h_g : ∫ g' =. prim g)
  : ∫ (f' * g) =. prim (f * g) - ∫ (f * g')
:= sorry

/-- The reciprocal rule needs countable zeros on all of `ℝ`, where primitives live. -/
theorem Inv {f F : ℝ → ℝ} (hF : ∫ f =. prim F) (hzero : (total F).CountableZeros) :
    ∫ (fun x ↦ -f x / F x ^ 2) =. prim (fun x ↦ (F x)⁻¹) := by
  rw [RFunction.countableZeros_total] at hzero
  obtain ⟨s, hsc, hs⟩ := PrimitiveExpr.spec.mp hF
  refine PrimitiveExpr.spec.mpr ⟨s ∪ {x | F x = 0}, hsc.union hzero, fun x hx => ?_⟩
  have hx' : x ∉ s ∧ F x ≠ 0 := by simpa only [Set.mem_union, Set.mem_setOf_eq, not_or] using hx
  have hd : D F x = the (f x) := hs x hx'.1
  have hz := hx'.2
  have hn : F x ^ 2 ≠ 0 := pow_ne_zero _ hz
  change_to =?
  calc
    _ =? -D F x / the (F x ^ 2) := by deriv_inv
    _ = the (-f x / F x ^ 2) := by rw [hd]; expr_simp

theorem Comp {f g F G : ℝ → ℝ} (hG : ∫ g =. prim G)
    (hpre : CountableDerivativePreimage F f G) :
    ∫ (fun x ↦ f (G x) * g x) =. prim (F ∘ G) := by
  classical
  obtain ⟨s, hsc, hs⟩ := PrimitiveExpr.spec.mp hG
  refine PrimitiveExpr.spec.mpr ⟨s ∪ {x | ¬ (D F (G x) = the (f (G x)))},
    hsc.union hpre, fun x hx => ?_⟩
  have hx' : x ∉ s ∧ D F (G x) = the (f (G x)) := by
    simpa only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] using hx
  change_to =?
  calc
    _ =? D F (G x) * D G x := by deriv_comp
    _ = the (f (G x) * g x) := by rw [hx'.2, hs x hx'.1]; expr_simp

theorem Div {f g F G : ℝ → ℝ} (hF : ∫ f =. prim F) (hG : ∫ g =. prim G)
    (hzero : (total G).CountableZeros) :
    ∫ (fun x ↦ (f x * G x - F x * g x) / G x ^ 2) =.
      prim (fun x ↦ F x / G x) := by
  rw [RFunction.countableZeros_total] at hzero
  obtain ⟨s, hsc, hs⟩ := PrimitiveExpr.spec.mp hF
  obtain ⟨t, htc, ht⟩ := PrimitiveExpr.spec.mp hG
  refine PrimitiveExpr.spec.mpr ⟨(s ∪ t) ∪ {x | G x = 0}, (hsc.union htc).union hzero,
    fun x hx => ?_⟩
  have hx' : (x ∉ s ∧ x ∉ t) ∧ G x ≠ 0 := by
    simpa only [Set.mem_union, Set.mem_setOf_eq, not_or] using hx
  have hn : G x ^ 2 ≠ 0 := pow_ne_zero _ hx'.2
  change_to =?
  calc
    _ =? (D F x * the (G x) - D G x * the (F x)) / the (G x ^ 2) := by deriv_div
    _ = the ((f x * G x - F x * g x) / G x ^ 2) := by
      rw [hs x hx'.1.1, ht x hx'.1.2]
      expr_simp; grind

end PrimitiveExprRule
