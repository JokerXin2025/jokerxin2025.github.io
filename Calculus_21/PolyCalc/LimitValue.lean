/-
    «Calculus_21».PolyCalc.LimitValue
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Prelude.Real'

open PolyCalc


namespace Calculus_21

inductive LimitValue
| finite (a : ℝ)
| posInfty
| negInfty
| unsignedInfty
| divergence
| unknown

instance : Coe ℝ' LimitValue where coe := fun
| .val a  => .finite a
| .undef  => .divergence

decl_info wrapper LimitValue.finite 0
decl_info templates LimitValue.posInfty + [
  "common" => template%:100 ${ r"+\infty" }$
]
decl_info templates LimitValue.negInfty + [
  "common" => template%:100 ${ r"+\infty" }$
]
decl_info templates LimitValue.unsignedInfty + [
  "common" => template%:100 ${ r"\infty" }$
]
decl_info templates LimitValue.divergence + [
  "common" | zh => template% { "发散" }
]
decl_info templates LimitValue.unknown + [
  "common" => template%:100 { "?" }
]

namespace LimitValue

inductive fallbackCore : LimitValue → LimitValue → Prop
| infty_divergence : fallbackCore .unsignedInfty .divergence
| pos_infty_infty : fallbackCore .posInfty .unsignedInfty
| neg_infty_infty : fallbackCore .negInfty .unsignedInfty
| unknown (A : LimitValue) : fallbackCore A .unknown

def isProper : LimitValue → Prop
| finite _  => True
| _         => False

instance : PolySystem LimitValue where
  fallbackCore := fallbackCore

instance : PolySystemWithTop LimitValue where
  top := .unknown
  terminal := fun x => PolyCalc.pe_of_fallbackCore <| .unknown x

instance : PolySystemWithProper LimitValue where
  isProper := isProper
  rigid A B := fun h _ => by cases B <;> cases h <;> trivial

instance : PolySystemWithProperCtor LimitValue ℝ where
  ctor := .finite
  ctor_isProper _ := by constructor

notation "pos_infty"  => LimitValue.posInfty
notation "neg_infty"  => LimitValue.negInfty
notation "infty"      => LimitValue.unsignedInfty
notation "diverg"     => LimitValue.divergence

instance : Add LimitValue where add
| the a, the b          => the (a + b)
| the _, pos_infty      => pos_infty
| the _, neg_infty      => neg_infty
| the _, infty          => infty
| the _, diverg         => diverg
| pos_infty, the _      => pos_infty
| pos_infty, pos_infty  => pos_infty
| neg_infty, the _      => neg_infty
| neg_infty, neg_infty  => neg_infty
| infty, the _          => infty
| diverg, the _         => diverg
| _, _                  => unknown

instance : Neg LimitValue where neg
| the a     => the (-a)
| pos_infty => neg_infty
| neg_infty => pos_infty
| infty     => infty
| diverg    => diverg
| _         => unknown

instance : Sub LimitValue := ⟨(· + -·)⟩

noncomputable instance : Mul LimitValue where mul
| the a, the b          => the (a * b)
| the a, pos_infty      =>
    if a > 0 then pos_infty
    else if a < 0 then neg_infty
    else unknown
| the a, neg_infty      =>
    if a > 0 then neg_infty
    else if a < 0 then pos_infty
    else unknown
| the a, infty          => if a ≠ 0 then infty else unknown
| the a, diverg         => if a ≠ 0 then diverg else unknown
| pos_infty, the a      =>
    if a > 0 then pos_infty
    else if a < 0 then neg_infty
    else unknown
| pos_infty, pos_infty  => pos_infty
| pos_infty, neg_infty  => neg_infty
| pos_infty, infty      => infty
| neg_infty, the a      =>
    if a > 0 then neg_infty
    else if a < 0 then pos_infty
    else unknown
| neg_infty, pos_infty  => neg_infty
| neg_infty, neg_infty  => pos_infty
| neg_infty, infty      => infty
| infty, the a          => if a ≠ 0 then infty else unknown
| infty, pos_infty      => infty
| infty, neg_infty      => infty
| infty, infty          => infty
| diverg, the a         => if a ≠ 0 then diverg else unknown
| _, _                  => unknown

noncomputable instance : Inv LimitValue where inv
| the a => if a ≠ 0 then the a⁻¹ else infty
| pos_infty    => the 0
| neg_infty    => the 0
| infty     => the 0
| _     => unknown

noncomputable instance : Div LimitValue := ⟨(· * ·⁻¹)⟩

noncomputable instance : Pow LimitValue LimitValue where pow
| the a, the b  =>
    if a = 0 ∧ b > 0 then the 0
    else if a > 0 then the (a ^ b)
    else unknown
| the a, pos_infty      =>
    if a > 1 then pos_infty
    else if 0 < a ∧ a < 1 then the 0
    else unknown
| the a, neg_infty      =>
    if a > 1 then the 0
    else if 0 < a ∧ a < 1 then pos_infty
    else unknown
| the _, infty          => unknown
| the _, diverg         => unknown
| pos_infty, the b      =>
    if b > 0 then pos_infty
    else if b < 0 then the 0
    else unknown
| pos_infty, pos_infty  => pos_infty
| pos_infty, neg_infty  => the 0
| _, _                  => unknown

section
variable (A B C : LimitValue)

theorem add_comm
  : A + B = B + A
:= by
  cases A <;> cases B <;> first
  | rfl
  | exact congrArg the <| add_comm _ _

theorem add_assoc
  : (A + B) + C = A + (B + C)
:= by
  cases A <;> cases B <;> cases C <;> first
  | rfl
  | exact congrArg the <| add_assoc _ _ _

instance : AddCommSemigroup LimitValue where
  add := Add.add
  add_assoc := add_assoc
  add_comm := add_comm

theorem mul_comm
  : A * B = B * A
:= by
  cases A <;> cases B <;> first
  | rfl
  | exact congrArg the <| mul_comm _ _

set_option maxHeartbeats 400000 in
-- Enumerating all 216 constructor triples and their sign branches.
theorem mul_assoc
  : (A * B) * C = A * (B * C)
:= by
  have h₁ : ∀ {a b : ℝ}, a * b > 0 ↔ 0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0 := mul_pos_iff
  have h₂ : ∀ {a b : ℝ}, a * b < 0 ↔ 0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b := mul_neg_iff
  cases A <;> cases B <;> cases C
  all_goals try exact congrArg the <| mul_assoc _ _ _
  all_goals dsimp only [HMul.hMul, Mul.mul] at h₁ h₂ ⊢
  all_goals dsimp only [PolySystemWithProperCtor.ctor, PolySystemWithTop.top]
  all_goals grind

noncomputable instance : CommSemigroup LimitValue where
  mul := Mul.mul
  mul_assoc := mul_assoc
  mul_comm := mul_comm

end

section
variable (a b : ℝ)
local notation (priority := high) "the" => finite

lemma finite_add
  : the a + the b = the (a + b)
:= rfl

lemma finite_neg
  : - the a = the (-a)
:= rfl

lemma finite_sub
  : the a - the b = the (a - b)
:= rfl

lemma finite_mul
  : the a * the b = the (a * b)
:= rfl

lemma finite_inv
  : a ≠ 0 → (the a)⁻¹ = the a⁻¹
:= by
  intro h
  change (if a ≠ 0 then the a⁻¹ else infty) = the a⁻¹
  rw_pos h

lemma finite_div
  : b ≠ 0 → the a / the b = the (a / b)
:= by
  intro h
  change the a * (if b ≠ 0 then the b⁻¹ else infty) = the (a / b)
  rw_pos h
  rfl

lemma finite_div_zero
  : a ≠ 0 → the a / the 0 = infty
:= by
  intro h
  change the a * (if 0 ≠ 0 then the 0⁻¹ else infty) = infty
  rw_neg not_ne_iff.mpr rfl
  change (if a ≠ 0 then infty else unknown) = infty
  rw_pos h

end

macro_rules
| `(tactic| expr_simp) => `(tactic|
    simp (discharger := auto_side_condition) only [
      PolySystemWithProperCtor.ctor,
      finite_add,
      finite_neg,
      finite_sub,
      finite_mul,
      finite_inv,
      finite_div,
      finite_div_zero
    ]
)

end LimitValue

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

namespace LimitValue.isProper
variable {P : Prop} {cond : Prop} {A B : LimitValue}

lemma getEq
  : A.isProper → ∃ a : ℝ, A = the a
:= by intro h; cases A <;> cases h; exact ⟨_, rfl⟩

lemma getPe
  : A.isProper → ∃ a : ℝ, A =. the a
:= by intro h; obtain ⟨a, ha⟩ := getEq h; exact ⟨a, PolyCalc.pe_of_eq ha⟩

lemma add_left
  : (A + B).isProper → A.isProper
:= by intro h; cases A <;> cases B <;> trivial

lemma add_right
  : (A + B).isProper → B.isProper
:= by intro h; rw [add_comm] at h; exact add_left h

lemma neg
  : (-A).isProper → A.isProper
:= by intro h; cases A <;> trivial

lemma mul_left
  : (A * B).isProper → A.isProper
:= by
  intro h
  cases A <;> cases B
  all_goals first
  | trivial
  | dsimp only [HMul.hMul, Mul.mul] at h; split_ifs at h <;> trivial

lemma mul_right
  : (A * B).isProper → B.isProper
:= by intro h; rw [mul_comm] at h; exact mul_left h

lemma inv_finite {a : ℝ}
  : (the a : LimitValue)⁻¹.isProper → a ≠ 0
:= by
  intro h h_b
  rw [h_b] at h
  change (if 0 ≠ 0 then the 0⁻¹ else infty).isProper at h
  rw_neg not_ne_iff.mpr rfl at h
  trivial

instance
  : AutoProperReflect A (∃ a : ℝ, A = the a) True
:= ⟨fun _ => getEq⟩

instance
  : AutoProperReflect A (∃ a : ℝ, A =. the a) True
:= ⟨fun _ => getPe⟩

instance [h : AutoProperReflect A P cond]
  : AutoProperReflect (A + B) P cond
:= ⟨(h.reflect · ·.add_left)⟩

instance [h : AutoProperReflect B P cond]
  : AutoProperReflect (A + B) P cond
:= ⟨(h.reflect · ·.add_right)⟩

instance [h : AutoProperReflect A P cond]
  : AutoProperReflect (-A) P cond
:= ⟨(h.reflect · ·.neg)⟩

instance [h : AutoProperReflect A P cond]
  : AutoProperReflect (A - B) P cond
:= ⟨(h.reflect · ·.add_left)⟩

instance [h : AutoProperReflect B P cond]
  : AutoProperReflect (A - B) P cond
:= ⟨(h.reflect · ·.add_right.neg)⟩

instance [h : AutoProperReflect A P cond]
  : AutoProperReflect (A * B) P cond
:= ⟨(h.reflect · ·.mul_left)⟩

instance [h : AutoProperReflect B P cond]
  : AutoProperReflect (A * B) P cond
:= ⟨(h.reflect · ·.mul_right)⟩

instance {a : ℝ}
  : AutoProperReflect (the a : LimitValue)⁻¹ (a ≠ 0) True
:= ⟨fun _ => inv_finite⟩

instance {n : ℕ} {a : ℝ}
  : AutoProperReflect (the (a ^ n) : LimitValue)⁻¹ (a ≠ 0) (n ≠ 0)
:= by
  constructor
  intro h_cond h_proper h_b
  apply inv_finite h_proper
  simp only [h_b, ne_eq, h_cond, not_false_eq_true, zero_pow]

instance {a : ℝ}
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (A / the a) P cond
:= ⟨(h.reflect · ·.mul_left)⟩

instance {a : ℝ}
    [h : AutoProperReflect (the a : LimitValue)⁻¹ P cond]
  : AutoProperReflect (A / the a) P cond
:= ⟨(h.reflect · ·.mul_right)⟩

end LimitValue.isProper

end Calculus_21
