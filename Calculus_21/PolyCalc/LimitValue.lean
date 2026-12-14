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
| diverg
| unknown

decl_info names LimitValue.finite + [
  en => "finite value (LimitValue)" ; zh => "有限值 (LimitValue)" ]
decl_info names LimitValue.posInfty + [
  en => "positive infinity (LimitValue)" ; zh => "正无穷 (LimitValue)" ]
decl_info names LimitValue.negInfty + [
  en => "negative infinity (LimitValue)" ; zh => "负无穷 (LimitValue)" ]
decl_info names LimitValue.unsignedInfty + [
  en => "infinity (LimitValue)" ; zh => "无穷 (LimitValue)" ]
decl_info names LimitValue.diverg + [
  en => "divergence (LimitValue)" ; zh => "发散 (LimitValue)" ]
decl_info names LimitValue.unknown + [
  en => "unknown value (LimitValue)" ; zh => "未知值 (LimitValue)" ]

decl_info wrapper LimitValue.finite 0
decl_info templates LimitValue.posInfty + [
  "common" => template% ${ r"+\infty" }$ ]
decl_info templates LimitValue.negInfty + [
  "common" => template% ${ r"+\infty" }$ ]
decl_info templates LimitValue.unsignedInfty + [
  "common" => template% ${ r"\infty" }$ ]
decl_info templates LimitValue.diverg + [
  "diverg" | en => template% { "divergence" }
  "diverg" | zh => template% { "发散" } ]
decl_info templates LimitValue.unknown + [
  "?" => template% { "?" }
  "unknown" | en => template% { "unknown" }
  "unknown" | zh => template% { "未知" } ]

instance : Coe ℝ' LimitValue where coe := fun
| .val a  => .finite a
| .undef  => .diverg

namespace LimitValue

inductive fallbackCore : LimitValue → LimitValue → Prop
| infty_divergence : fallbackCore .unsignedInfty .diverg
| pos_infty_infty : fallbackCore .posInfty .unsignedInfty
| neg_infty_infty : fallbackCore .negInfty .unsignedInfty
| unknown (A : LimitValue) : fallbackCore A .unknown

def isProper : LimitValue → Prop
| finite _  => True
| _         => False

instance : PolySystem LimitValue where
  fallbackCore := fallbackCore
derive_poly_system ℝ → LimitValue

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
notation "diverg"     => LimitValue.diverg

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

private lemma neg_neg
  : -(-A) = A
:= by
  cases A <;> first
  | rfl
  | exact congrArg the <| _root_.neg_neg _

private lemma unknown_mul
  : unknown * A = unknown
:= by
  cases A <;> rfl

private lemma not_isProper_neg {A : LimitValue} (hA : ¬ A.isProper)
  : ¬ (-A).isProper
:= by
  cases A <;> trivial

private lemma not_isProper_mul_right {A B : LimitValue} (hB : ¬ B.isProper)
  : ¬ (A * B).isProper
:= by
  cases B <;> first
  | exact (hB trivial).elim
  | cases A <;> first
    | trivial
    | (dsimp only [HMul.hMul, Mul.mul]; split_ifs <;> trivial)

private lemma not_isProper_mul_left {A B : LimitValue} (hA : ¬ A.isProper)
  : ¬ (A * B).isProper
:= by
  rw [mul_comm]
  exact not_isProper_mul_right hA

private lemma finite_mul_of_pos {a : ℝ} (ha : a > 0) {B : LimitValue} (hB : ¬ B.isProper)
  : the a * B = B
:= by
  have hne : a ≠ 0 := ha.ne'
  cases B <;> first
  | exact (hB trivial).elim
  | rfl
  | simp [HMul.hMul, Mul.mul, ha, hne]

private lemma finite_mul_of_neg {a : ℝ} (ha : a < 0) {B : LimitValue} (hB : ¬ B.isProper)
  : the a * B = -B
:= by
  have ha' : ¬ a > 0 := not_lt.mpr ha.le
  have hne : a ≠ 0 := ha.ne
  cases B <;> first
  | exact (hB trivial).elim
  | rfl
  | simp [HMul.hMul, Mul.mul, Neg.neg, ha, ha', hne]

private lemma zero_mul_of_not_isProper {B : LimitValue} (hB : ¬ B.isProper)
  : the (0 : ℝ) * B = unknown
:= by
  cases B <;> first
  | exact (hB trivial).elim
  | rfl
  | simp [HMul.hMul, Mul.mul]

private lemma eq_finite_or_not_isProper (A : LimitValue)
  : (∃ a : ℝ, A = the a) ∨ ¬ A.isProper
:= by
  cases A with
  | finite a => exact .inl ⟨a, rfl⟩
  | _ => exact .inr not_false

private lemma neg_mul_of_not_isProper {B : LimitValue} (hB : ¬ B.isProper) (C : LimitValue)
  : (-B) * C = -(B * C)
:= by
  have hB' : ¬ (-B).isProper := not_isProper_neg hB
  rcases eq_finite_or_not_isProper C with ⟨c, rfl⟩ | hC
  · rw [mul_comm (-B), mul_comm B]
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · rw [finite_mul_of_neg hc hB', finite_mul_of_neg hc hB]
    · rw [zero_mul_of_not_isProper hB', zero_mul_of_not_isProper hB]; rfl
    · rw [finite_mul_of_pos hc hB', finite_mul_of_pos hc hB]
  · cases B <;> first
    | exact (hB trivial).elim
    | cases C <;> first
      | exact (hC trivial).elim
      | rfl

private lemma finite_mul_assoc (a : ℝ) (B C : LimitValue)
  : (the a * B) * C = the a * (B * C)
:= by
  rcases eq_finite_or_not_isProper B with ⟨b, rfl⟩ | hB
  · rcases eq_finite_or_not_isProper C with ⟨c, rfl⟩ | hC
    · exact congrArg the <| _root_.mul_assoc a b c
    · have hBC : ¬ (the b * C).isProper := not_isProper_mul_right hC
      change the (a * b) * C = the a * (the b * C)
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [finite_mul_of_neg ha hBC]
        rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [finite_mul_of_pos (mul_pos_of_neg_of_neg ha hb) hC,
              finite_mul_of_neg hb hC, neg_neg]
        · rw [mul_zero, zero_mul_of_not_isProper hC]; rfl
        · rw [finite_mul_of_neg (mul_neg_of_neg_of_pos ha hb) hC,
              finite_mul_of_pos hb hC]
      · rw [zero_mul, zero_mul_of_not_isProper hC, zero_mul_of_not_isProper hBC]
      · rw [finite_mul_of_pos ha hBC]
        rcases lt_trichotomy b 0 with hb | rfl | hb
        · rw [finite_mul_of_neg (mul_neg_of_pos_of_neg ha hb) hC,
              finite_mul_of_neg hb hC]
        · rw [mul_zero]
        · rw [finite_mul_of_pos (mul_pos ha hb) hC,
              finite_mul_of_pos hb hC]
  · have hBC : ¬ (B * C).isProper := not_isProper_mul_left hB
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [finite_mul_of_neg ha hB, finite_mul_of_neg ha hBC, neg_mul_of_not_isProper hB]
    · rw [zero_mul_of_not_isProper hB, unknown_mul, zero_mul_of_not_isProper hBC]
    · rw [finite_mul_of_pos ha hB, finite_mul_of_pos ha hBC]

private lemma assoc_mid {X : LimitValue} (h : ∀ B C, (X * B) * C = X * (B * C))
    (A C : LimitValue)
  : (A * X) * C = A * (X * C)
:= by
  rw [mul_comm A X, h, mul_comm A C, ← h, mul_comm _ A]

private lemma assoc_right {X : LimitValue} (h : ∀ B C, (X * B) * C = X * (B * C))
    (A B : LimitValue)
  : (A * B) * X = A * (B * X)
:= by
  rw [mul_comm (A * B) X, mul_comm A B, ← h, mul_comm X B, mul_comm _ A]

theorem mul_assoc
  : (A * B) * C = A * (B * C)
:= by
  cases A with
  | finite a => exact finite_mul_assoc a B C
  | _ =>
    cases B with
    | finite b => exact assoc_mid (finite_mul_assoc b) _ C
    | _ =>
      cases C with
      | finite c => exact assoc_right (finite_mul_assoc c) _ _
      | _ => rfl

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
