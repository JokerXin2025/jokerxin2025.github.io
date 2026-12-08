/-
    «Calculus_21».Sequence.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Prelude


#page sub title "Definition of RSequence"

/-- Real-valued sequence with domain -/
def RSequence (Da : NSet) :=
  {x // x ∈ Da} → ℝ

def RSequence.total (a : ℕ → ℝ) : RSequence .univ := fun x ↦ a x


#page sub title "RSequence Operations"

namespace RSequence
variable {Da Db : NSet} (k : ℝ) (a : RSequence Da) (b : RSequence Db)

/-- Scalar multiplication of real-valued function. -/
def smul : RSequence Da :=
  fun x ↦ k * a x

/-- Addition of real-valued function. -/
def add : RSequence <| Da ∩ Db :=
  fun x ↦ a ⟨x, x.property.1⟩ + b ⟨x, x.property.2⟩

/-- Negation of real-valued function. -/
def neg : RSequence Da :=
  fun x ↦ - a x

/-- Subtraction of real-valued function. -/
def sub : RSequence <| Da ∩ Db :=
  fun x ↦ a ⟨x, x.property.1⟩ - b ⟨x, x.property.2⟩

/-- Multiplication of real-valued function. -/
def mul : RSequence <| Da ∩ Db :=
  fun x ↦ a ⟨x, x.property.1⟩ * b ⟨x, x.property.2⟩

/-- Multiplicative inverse of real-valued function. -/
noncomputable def inv : RSequence <| {x | ∃ hx : x ∈ Da, a ⟨x, hx⟩ ≠ 0} :=
  fun x ↦ (a ⟨x, x.property.1⟩)⁻¹

/-- Division of real-valued function. -/
noncomputable def div : RSequence <| Da ∩ {x | ∃ hx : x ∈ Db, b ⟨x, hx⟩ ≠ 0} :=
  fun x ↦ a ⟨x, x.property.1⟩ / b ⟨x, x.property.2.1⟩

/-- Multiplicative exponentiation of real-valued function. -/
noncomputable def pow : RSequence <| Db ∩ {x | ∃ hx : x ∈ Da, 0 < a ⟨x, hx⟩} :=
  fun x ↦ a ⟨x, x.property.2.1⟩ ^ b ⟨x, x.property.1⟩

instance : DHSMul ℝ (RSequence Da)
  (fun _ _ => RSequence Da) := ⟨smul⟩
instance : DHAdd (RSequence Da) (RSequence Db)
  (fun _ _ => RSequence <| Da ∩ Db) := ⟨add⟩
instance : DNeg (RSequence Da)
  (fun _ => RSequence Da) := ⟨neg⟩
instance : DHSub (RSequence Da) (RSequence Db)
  (fun _ _ => RSequence <| Da ∩ Db) := ⟨sub⟩
instance : DHMul (RSequence Da) (RSequence Db)
  (fun _ _ => RSequence <| Da ∩ Db) := ⟨mul⟩
noncomputable instance : DHPow (RSequence Da) ℕ
  (fun _ _ => RSequence Da) := ⟨fun a n x ↦ NPow.npow n (a x)⟩
noncomputable instance : DHPow (RSequence Da) ℤ
  (fun _ _ => RSequence Da) := ⟨fun a n x ↦ ZPow.zpow n (a x)⟩
noncomputable instance : DInv (RSequence Da)
  (fun a => RSequence <| {x | ∃ hx : x ∈ Da, a ⟨x, hx⟩ ≠ 0}) := ⟨inv⟩
noncomputable instance : DHDiv (RSequence Da) (RSequence Db)
  (fun _ b => RSequence <| Da ∩ {x | ∃ hx : x ∈ Db, b ⟨x, hx⟩ ≠ 0}) := ⟨div⟩
noncomputable instance : DHPow (RSequence Da) (RSequence Db)
  (fun a _ => RSequence <| Db ∩ {x | ∃ hx : x ∈ Da, 0 < a ⟨x, hx⟩}) := ⟨pow⟩

end RSequence
