/-
    «Calculus_21».Limit.Expr.Algebra
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Init


instance : Add LimitValue where add
| the a, the b  => the (a + b)
| the _, +∞     => +∞
| the _, -∞     => -∞
| the _, ∞      => ∞
| the _, diverg => diverg
| +∞, the _     => +∞
| +∞, +∞        => +∞
| -∞, the _     => -∞
| -∞, -∞        => -∞
| ∞, the _      => ∞
| diverg, the _ => diverg
| _, _          => unknown

instance : Neg LimitValue where neg
| the a   => the (-a)
| +∞      => -∞
| -∞      => +∞
| ∞       => ∞
| diverg  => diverg
| _       => unknown

instance : Sub LimitValue := ⟨(· + -·)⟩

noncomputable instance : Mul LimitValue where mul
| the a, the b  => the (a * b)
| the a, +∞     => if a > 0 then +∞ else if a < 0 then -∞ else unknown
| the a, -∞     => if a > 0 then -∞ else if a < 0 then +∞ else unknown
| the a, ∞      => if a ≠ 0 then ∞ else unknown
| the a, diverg => if a ≠ 0 then diverg else unknown
| +∞, the a     => if a > 0 then +∞ else if a < 0 then -∞ else unknown
| +∞, +∞        => +∞
| +∞, -∞        => -∞
| +∞, ∞         => ∞
| -∞, the a     => if a > 0 then -∞ else if a < 0 then +∞ else unknown
| -∞, +∞        => -∞
| -∞, -∞        => +∞
| -∞, ∞         => ∞
| ∞, the a      => if a ≠ 0 then ∞ else unknown
| ∞, +∞         => ∞
| ∞, -∞         => ∞
| ∞, ∞          => ∞
| diverg, the a => if a ≠ 0 then diverg else unknown
| _, _          => unknown

noncomputable instance : Inv LimitValue where inv
| the a => if a ≠ 0 then the a⁻¹ else ∞
| +∞    => the 0
| -∞    => the 0
| ∞     => the 0
| _     => unknown

noncomputable instance : Div LimitValue := ⟨(· * ·⁻¹)⟩

noncomputable instance : Pow LimitValue LimitValue where pow
| the a, the b  => if a = 0 ∧ b > 0 then the 0
                   else if a > 0 then the (a ^ b) else unknown
| the a, +∞     => if a > 1 then +∞ else if 0 < a ∧ a < 1 then the 0 else unknown
| the a, -∞     => if a > 1 then the 0 else if 0 < a ∧ a < 1 then +∞ else unknown
| the _, ∞      => unknown
| the _, diverg => unknown
| +∞, the b     => if b > 0 then +∞ else if b < 0 then the 0 else unknown
| +∞, +∞        => +∞
| +∞, -∞        => the 0
| _, _          => unknown

namespace LimitValue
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
  change (if a ≠ 0 then the a⁻¹ else ∞) = the a⁻¹
  rw_pos h

lemma finite_div
  : b ≠ 0 → the a / the b = the (a / b)
:= by
  intro h
  change the a * (if b ≠ 0 then the b⁻¹ else ∞) = the (a / b)
  rw_pos h
  rfl

lemma finite_div_zero
  : a ≠ 0 → the a / the 0 = ∞
:= by
  intro h
  change the a * (if 0 ≠ 0 then the 0⁻¹ else ∞) = ∞
  rw_neg not_ne_iff.mpr rfl
  change (if a ≠ 0 then ∞ else unknown) = ∞
  rw_pos h

macro_rules
| `(tactic| expr_simp) => `(tactic| focus
  simp (discharger := auto_side_condition) only [
    PolySystemWithProperCtor.ctor,
    LimitValue.finite_add,
    LimitValue.finite_neg,
    LimitValue.finite_sub,
    LimitValue.finite_mul,
    LimitValue.finite_inv,
    LimitValue.finite_div,
    LimitValue.finite_div_zero
  ]
)

end

end LimitValue
