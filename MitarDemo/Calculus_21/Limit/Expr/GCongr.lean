/-
    «Calculus_21».Limit.Expr.GCongr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Algebra

open PolyCalc


instance : PolyCongr₂ (fun A B : LimitValue ↦ A + B) := by
  apply PolyCongr₂.of_comm
  · exact add_comm
  · intro _ _ B h
    cases h <;> cases B <;> exact pe_of_fallbackCore (by constructor)

instance : PolyCongr (fun A : LimitValue ↦ -A) where
  map_fallbackCore := by
    intro _ _ h
    cases h <;> exact pe_of_fallbackCore (by constructor)

instance : PolyCongr₂ (fun A B : LimitValue ↦ A - B) := by
  apply PolyCongr₂.of_congr
  intro _ _ _ _ hA hB
  apply PolyCongr₂.congr (fun x y : LimitValue ↦ x + y) hA
  exact PolyCongr.congr (fun x : LimitValue ↦ -x) hB

instance : PolyCongr₂ (fun A B : LimitValue ↦ A * B) := by
  apply PolyCongr₂.of_comm
  · exact mul_comm
  · intro _ _ B h
    cases h <;> cases B
    all_goals dsimp only [HMul.hMul, Mul.mul,
      PolySystemWithTop.top, PolySystemWithProperCtor.ctor]
    all_goals try split_ifs
    all_goals first
    | rfl
    | exact pe_of_fallbackCore (by constructor)
    | try grind

instance : PolyCongr (fun A : LimitValue ↦ A⁻¹) where
  map_fallbackCore := by
    intro _ _ h
    cases h
    all_goals first
    | rfl
    | exact pe_unknown

instance : PolyCongr₂ (fun A B : LimitValue ↦ A / B) := by
  apply PolyCongr₂.of_congr
  intro _ _ _ _ hA hB
  apply PolyCongr₂.congr (fun x y : LimitValue ↦ x * y) hA
  exact PolyCongr.congr (fun x : LimitValue ↦ x⁻¹) hB

instance : PolyCongr₂ (fun A B : LimitValue ↦ A ^ B) where
  map_fallbackCore_left := by
    intro _ _ _ h
    cases h <;> exact pe_unknown
  map_fallbackCore_right := by
    intro A _ _ h
    cases h <;> cases A <;> exact pe_unknown

section
variable {A A' B B' : LimitValue}

@[gcongr]
private theorem add_congr_eq
  : A = A' → B = B' → A + B = A' + B'
:= by grind

@[gcongr]
private theorem neg_congr_eq
  : A = A' → -A = -A'
:= by grind

@[gcongr]
private theorem sub_congr_eq
  : A = A' → B = B' → A - B = A' - B'
:= by grind

@[gcongr]
private theorem mul_congr_eq
  : A = A' → B = B' → A * B = A' * B'
:= by grind

@[gcongr]
private theorem inv_congr_eq
  : A = A' → A⁻¹ = A'⁻¹
:= by grind

@[gcongr]
private theorem div_congr_eq
  : A = A' → B = B' → A / B = A' / B'
:= by grind

@[gcongr]
private theorem pow_congr_eq
  : A = A' → B = B' → A ^ B = A' ^ B'
:= by grind

end
