/-
    «Calculus_21».Derivative.Higher.Expr.Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Derivative.Defs


/-! # Higher Derivative Expressions -/

inductive NthDerivValue
| exists (value : ℝ)
| notExists
| unknown

instance : PolyCalc NthDerivValue where
  fallbackCore := fun _ _ => False
  unknown := .unknown

scoped[NthDerivValue] notation "the" => NthDerivValue.exists
scoped[NthDerivValue] notation "null" => NthDerivValue.notExists
scoped[NthDerivValue] notation "unknown" => NthDerivValue.unknown

namespace NthDerivValue
open scoped NthDerivValue
variable {A B : NthDerivValue} {d : ℝ}

theorem polyEq_iff : A =. B ↔ A = B ∨ B = .unknown := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ step ih =>
      cases step with
      | core hcore => exact False.elim hcore
      | «unknown» => exact Or.inr rfl
  · rintro (h | h)
    · exact PolyCalc.pe_of_eq h
    · subst B
      exact PolyCalc.pe_unknown A

theorem polyEq_exists_iff : A =. .exists d ↔ A = .exists d := by
  rw [polyEq_iff]
  simp

theorem polyEq_notExists_iff : A =. .notExists ↔ A = .notExists := by
  rw [polyEq_iff]
  simp

theorem polyEq_unknown : A =. .unknown := PolyCalc.pe_unknown A

def isProper : NthDerivValue → Prop
| .exists _ => True
| _ => False

instance : ProperClass NthDerivValue where
  isProper := isProper
  rigid A B := by
    intro h hB
    cases B with
    | «exists» d => exact polyEq_exists_iff.mp h
    | notExists => exact False.elim hB
    | «unknown» => exact False.elim hB

end NthDerivValue

open Classical in
noncomputable def NthDerivExpr
    (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : NthDerivValue :=
  if h : isNthDerivableAt n (total f) x then
    .exists (choose h)
  else .notExists

theorem_info NthDerivExpr {
  name := "N-th Order Derivative Expression",
  tags := ["_Expr_", "Function", "NthDerivExpr"]
}

macro "D[" n:term "]" : term => `(NthDerivExpr $n)


/-! # Bridges between Higher Derivatives and Expressions -/

namespace NthDerivValue
open scoped NthDerivValue
variable {n : ℕ} {f : ℝ → ℝ} {x d : ℝ} {A : NthDerivValue}

/-- The meaning of a higher derivative expression at a given function and point. -/
def Sem (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : NthDerivValue → Prop
| .exists d => NthDeriv n (total f) x d
| .notExists => ¬ isNthDerivableAt n (total f) x
| .unknown => True

open Classical in
theorem eval_exists_iff
  : D[n] f x = .exists d ↔ NthDeriv n (total f) x d
:= by
  unfold NthDerivExpr
  split
  · rename_i h
    constructor
    · intro heq
      have hv := NthDerivValue.exists.inj heq
      exact hv ▸ choose_spec h
    · intro hv
      exact congrArg NthDerivValue.exists (NthDeriv_Unique (choose_spec h) hv)
  · rename_i h
    constructor
    · intro heq
      cases heq
    · intro hv
      exact (h ⟨d, hv⟩).elim

open Classical in
theorem eval_notExists_iff
  : D[n] f x = .notExists ↔ ¬ isNthDerivableAt n (total f) x
:= by
  unfold NthDerivExpr
  split
  · rename_i h
    constructor
    · intro heq
      cases heq
    · intro hn
      exact (hn h).elim
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩

open Classical in
theorem eval_ne_unknown : D[n] f x ≠ .unknown := by
  unfold NthDerivExpr
  split <;> simp

theorem eval_bridge
  : D[n] f x =. A ↔ Sem n f x A
:= by
  cases A with
  | «exists» d => exact polyEq_exists_iff.trans eval_exists_iff
  | notExists => exact polyEq_notExists_iff.trans eval_notExists_iff
  | «unknown» => exact ⟨fun _ => trivial, fun _ => polyEq_unknown⟩

theorem eval_polyEq_exists_iff
  : D[n] f x =. .exists d ↔ NthDeriv n (total f) x d
:= eval_bridge

theorem eval_polyEq_notExists_iff
  : D[n] f x =. .notExists ↔ ¬ isNthDerivableAt n (total f) x
:= eval_bridge

theorem eval_exists
    (h : NthDeriv n (total f) x d)
  : D[n] f x =. .exists d
:= eval_polyEq_exists_iff.mpr h

theorem eval_from_exists
  : D[n] f x =. .exists d → NthDeriv n (total f) x d
:= eval_polyEq_exists_iff.mp

theorem eval_notExists
    (h : ¬ isNthDerivableAt n (total f) x)
  : D[n] f x =. .notExists
:= eval_polyEq_notExists_iff.mpr h

theorem eval_from_notExists
  : D[n] f x =. .notExists → ¬ isNthDerivableAt n (total f) x
:= eval_polyEq_notExists_iff.mp

theorem eval_exists_iff_derivable
  : (∃ d, D[n] f x =. .exists d) ↔ isNthDerivableAt n (total f) x
:= by
  simp only [eval_polyEq_exists_iff, isNthDerivableAt]

theorem eval_isProper_iff
  : (D[n] f x).isProper ↔ isNthDerivableAt n (total f) x
:= by
  constructor
  · intro h
    cases h_eval : D[n] f x with
    | «exists» d => exact ⟨d, eval_exists_iff.mp h_eval⟩
    | notExists => simp [isProper, h_eval] at h
    | «unknown» => simp [isProper, h_eval] at h
  · rintro ⟨d, hd⟩
    rw [eval_exists_iff.mpr hd]
    trivial

theorem eval_zero
  : D[0] f x = the (f x)
:= eval_exists_iff.mpr ⟨rfl, trivial⟩

end NthDerivValue
