/-
    «Calculus_21».Integral.PrimitiveExpr.GCongr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.PrimitiveExpr.Init

namespace PrimitiveEquivalent
variable {k : ℝ} {f g f' g' : ℝ → ℝ}

@[gcongr]
private theorem add_gcongr
  : f ~ f' → g ~ g' → f + g ~ f' + g'
:= by
  rintro ⟨s, hsc, hs⟩ ⟨t, htc, ht⟩
  refine ⟨s ∪ t, hsc.union htc, fun x hx => ?_⟩
  have hx' : x ∉ s ∧ x ∉ t := by simpa only [Set.mem_union, not_or] using hx
  change_to =.
  calc
    _  =  D ((f - f') + (g - g')) x
          := by congr; grind
    _  =. D (f - f') x + D (g - g') x
          := by deriv_add
    _  =  the 0
          := by rw [hs x hx'.1, ht x hx'.2]; expr_simp; grind

@[gcongr]
private theorem neg_gcongr
  : f ~ f' → -f ~ -f'
:= by
  intro ⟨s, hsc, hs⟩
  exists s
  script_split_and
  · exact hsc
  · intro x hx
    change_to =.
    calc
      _  =  D (-(f - f')) x
            := by congr; grind
      _  =. - D (f - f') x
            := by deriv_neg
      _  =  the 0
            := by rw [hs x hx]; expr_simp; grind

@[gcongr]
private theorem sub_gcongr
  : f ~ f' → g ~ g' → f - g ~ f' - g'
:= by
  intro hf hg
  simpa only [sub_eq_add_neg] using hf.add_gcongr hg.neg_gcongr

@[gcongr]
private theorem smul_gcongr
  : f ~ f' → k • f ~ k • f'
:= by
  rintro ⟨s, hsc, hs⟩
  exists s
  script_split_and
  · exact hsc
  · intro x hx
    change_to =.
    calc
      _  =  D (k • (f - f')) x
            := by congr; symm; apply smul_sub
      _  =. the k * D (f - f') x
            := by deriv_smul
      _  =  the 0
            := by rw [hs x hx]; expr_simp; grind

end PrimitiveEquivalent

namespace PrimitiveValue
variable {k : ℝ} {A A' B B' : PrimitiveValue}

@[gcongr]
private theorem neg_congr
  : A =. A' → -A =. -A'
:= by
  intro h
  cases A <;> cases A'
  all_goals first
  | exact (unknown_not_polyEq_primitive _ h).elim
  | exact PolyCalc.pe_unknown
  | exact primitive_polyEq_iff.mpr (primitive_polyEq_iff.mp h).neg_gcongr

@[gcongr]
private theorem smul_congr
  : A =. A' → k • A =. k • A'
:= by
  intro h
  cases A <;> cases A'
  all_goals first
  | exact (unknown_not_polyEq_primitive _ h).elim
  | exact PolyCalc.pe_unknown
  | exact primitive_polyEq_iff.mpr (primitive_polyEq_iff.mp h).smul_gcongr

@[gcongr]
private theorem add_congr
  : A =. A' → B =. B' → A + B =. A' + B'
:= by
  intro h₁ h₂
  cases A <;> cases A' <;> cases B <;> cases B'
  all_goals first
  | exact (unknown_not_polyEq_primitive _ h₁).elim
  | exact (unknown_not_polyEq_primitive _ h₂).elim
  | exact PolyCalc.pe_unknown
  | exact primitive_polyEq_iff.mpr
          ((primitive_polyEq_iff.mp h₁).add_gcongr (primitive_polyEq_iff.mp h₂))

@[gcongr]
private theorem sub_congr
  : A =. A' → B =. B' → A - B =. A' - B'
:= fun h₁ h₂ => add_congr h₁ (neg_congr h₂)

end PrimitiveValue
