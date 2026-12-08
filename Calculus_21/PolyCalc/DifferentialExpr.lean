/-
    «Calculus_21».PolyCalc.DifferentialExpr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Derivative.Defs

open PolyCalc


namespace Calculus_21

inductive DifferentialExpr (a : ℝ) where
| dx
| deriv (f : RFunction)
| add (A B : DifferentialExpr a)
| neg (A : DifferentialExpr a)
| smul (c : ℝ) (A : DifferentialExpr a)
| unknown

namespace DifferentialExpr
variable {a : ℝ}

instance : Add (DifferentialExpr a) := ⟨.add⟩
instance : Neg (DifferentialExpr a) := ⟨.neg⟩
instance : Sub (DifferentialExpr a) := ⟨(· + -·)⟩
instance : SMul ℝ (DifferentialExpr a) := ⟨.smul⟩
instance : HMul ℝ (DifferentialExpr a) (DifferentialExpr a) := ⟨.smul⟩
instance : Zero (DifferentialExpr a) := ⟨.smul 0 .dx⟩

/-- Only finite values of the existing derivative expression have a
differential coefficient. In particular divergence is never `0 * dx`. -/
def finitePart : LimitValue → Option ℝ
| .finite c => some c
| _ => none

noncomputable def eval : DifferentialExpr a → Option ℝ
| .dx => some 1
| .deriv f => finitePart (DerivExpr f a)
| .add A B => do return (← eval A) + (← eval B)
| .neg A => do return -(← eval A)
| .smul c A => do return c * (← eval A)
| .unknown => none

def Sem (A : DifferentialExpr a) : Set ℝ :=
  match A.eval with
  | some c => {r | r = c}
  | none => Set.univ

instance : PolySystem (DifferentialExpr a) where
  fallbackCore A B := A.Sem ⊆ B.Sem

theorem polyEq_iff_sem_subset {A B : DifferentialExpr a}
  : A =. B ↔ A.Sem ⊆ B.Sem
:= by
  constructor
  · intro h
    induction h with
    | refl => exact Set.Subset.refl _
    | tail _ step ih =>
      cases step with
      | core hc => exact ih.trans hc
      | «unknown» => exact Set.subset_univ _
  · intro h
    exact PolyCalc.pe_of_fallbackCore (A := A) (B := B) h

theorem sem_some_iff {A : DifferentialExpr a} {c : ℝ}
  : A.Sem ⊆ {c} ↔ A.eval = some c
:= by
  unfold Sem
  cases h : A.eval with
  | none =>
    constructor
    · intro hs
      have h₂ : c + 1 = c := hs (Set.mem_univ (c + 1))
      exfalso
      linarith
    · intro heq
      cases heq
  | some d =>
    constructor
    · intro hs
      exact congrArg some (hs (show d ∈ {d} from rfl))
    · intro heq
      have hdc : d = c := Option.some.inj heq
      intro r hr
      exact hr.trans hdc

theorem result_iff {A : DifferentialExpr a} {c : ℝ}
  : A =. c * (.dx : DifferentialExpr a) ↔ A.eval = some c
:= by
  rw [polyEq_iff_sem_subset]
  simpa [Sem, eval] using (sem_some_iff (A := A) (c := c))

def Defined (A : DifferentialExpr a) : Prop := ∃ c, A.eval = some c

/-- The coefficient in the existing limit-expression language. -/
def toCoeffExpr (A : DifferentialExpr a) : LimitValue :=
  match A.eval with
  | some c => the c
  | none => LimitValue.unknownLimit

theorem coeffExpr_iff {A : DifferentialExpr a} {c : ℝ}
  : A =. c * (.dx : DifferentialExpr a) ↔ A.toCoeffExpr =. the c
:= by
  rw [result_iff, LimitValue.pe_finite_iff]
  cases h : A.eval <;> simp [toCoeffExpr, h]

/-- Equality of information, as opposed to the one-way calculation `=.`. -/
def Equiv (A B : DifferentialExpr a) : Prop := A.eval = B.eval
infix:50 " ≃ᵈ " => Equiv

theorem equiv_iff {A B : DifferentialExpr a} :
    A ≃ᵈ B ↔ A =. B ∧ B =. A := by
  rw [Equiv, polyEq_iff_sem_subset, polyEq_iff_sem_subset]
  cases ha : A.eval with
  | none =>
    cases hb : B.eval with
    | none => simp [Sem, ha, hb]
    | some d =>
      constructor
      · intro heq; cases heq
      · intro hs
        have : A.eval = some d := sem_some_iff.mp (by simpa [Sem, hb] using hs.1)
        simp [ha] at this
  | some c =>
    cases hb : B.eval with
    | none =>
      constructor
      · intro heq; cases heq
      · intro hs
        have : B.eval = some c := sem_some_iff.mp (by simpa [Sem, ha] using hs.2)
        simp [hb] at this
    | some d =>
      constructor
      · intro heq
        have hcd : c = d := Option.some.inj heq
        simp [Sem, ha, hb, hcd]
      · intro hs
        have hh : A.eval = some d := sem_some_iff.mp (by simpa [Sem, hb] using hs.1)
        exact ha.symm.trans hh

theorem coeff_eval (c : ℝ) :
    (c * (.dx : DifferentialExpr a)).eval = some c := by
  simp [eval]

theorem unknown_not_result (c : ℝ) :
    ¬ ((.unknown : DifferentialExpr a) =. c * (.dx : DifferentialExpr a)) := by
  rw [result_iff]
  simp [eval]

@[gcongr]
theorem smul_congr {A B : DifferentialExpr a} (c : ℝ)
    (h : A =. B) : c * A =. c * B := by
  rw [polyEq_iff_sem_subset] at h ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some d =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using h : A.Sem ⊆ {d})
    simp [Sem, eval, ha, hb]

theorem zero_mul_defined {A : DifferentialExpr a} (h : A.Defined) :
    (0 : ℝ) * A ≃ᵈ (0 : ℝ) * (.dx : DifferentialExpr a) := by
  obtain ⟨c, hc⟩ := h
  simp [Equiv, eval, hc]

theorem sub_self_defined {A : DifferentialExpr a} (h : A.Defined) :
    A - A ≃ᵈ (0 : ℝ) * (.dx : DifferentialExpr a) := by
  obtain ⟨c, hc⟩ := h
  change (A + -A).eval = (((0 : ℝ) * (.dx : DifferentialExpr a))).eval
  simp [eval, hc]

theorem collect_dx (p q : ℝ) :
    (p * (.dx : DifferentialExpr a) + q * (.dx : DifferentialExpr a)) ≃ᵈ
      (p + q) * (.dx : DifferentialExpr a) := by
  simp [Equiv, eval]

theorem sub_dx (p q : ℝ) :
    (p * (.dx : DifferentialExpr a) - q * (.dx : DifferentialExpr a)) ≃ᵈ
      (p - q) * (.dx : DifferentialExpr a) := by
  change (p * (.dx : DifferentialExpr a) + -(q * (.dx : DifferentialExpr a))).eval = _
  simp [eval, sub_eq_add_neg]

theorem smul_dx (p q : ℝ) :
    (p * (q * (.dx : DifferentialExpr a))) ≃ᵈ
      (p * q) * (.dx : DifferentialExpr a) := by
  simp [Equiv, eval, mul_assoc]

end DifferentialExpr

/-- The differential of `f` at `a`, rather than the differential of its value. -/
def DifferentialExpr (f : ℝ → ℝ) (a : ℝ) : DifferentialExpr a :=
  .deriv f

namespace DifferentialExpr

variable {a c : ℝ} {f : ℝ → ℝ} {dom : Set ℝ}

theorem iff_derivExpr :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) ↔
      DerivExpr f a =. the c := by
  rw [DifferentialExpr.result_iff, DifferentialExpr]
  cases h : DerivExpr f a with
  | finite d =>
    simp only [DifferentialExpr.eval, DifferentialExpr.finitePart]
    rw [LimitValue.pe_finite_iff]
    simp only [h, LimitValue.finite.injEq, Option.some.injEq]
  | unknownLimit => simp [DifferentialExpr.eval, DifferentialExpr.finitePart,
      LimitValue.pe_finite_iff, h]
  | posInfty => simp [DifferentialExpr.eval, DifferentialExpr.finitePart,
      LimitValue.pe_finite_iff, h]
  | negInfty => simp [DifferentialExpr.eval, DifferentialExpr.finitePart,
      LimitValue.pe_finite_iff, h]
  | unsignedInfty => simp [DifferentialExpr.eval, DifferentialExpr.finitePart,
      LimitValue.pe_finite_iff, h]
  | divergence => simp [DifferentialExpr.eval, DifferentialExpr.finitePart,
      LimitValue.pe_finite_iff, h]

theorem coeffExpr_iff :
    (DifferentialExpr f a).toCoeffExpr =. the c ↔
      DerivExpr f a =. the c :=
  DifferentialExpr.coeffExpr_iff.symm.trans iff_derivExpr

theorem iff_deriv :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) ↔
      Deriv (total f) a c := by
  rw [iff_derivExpr]
  constructor
  · exact Deriv.fromDerivExpr ⟨1, zero_lt_one, Set.subset_univ _⟩
  · exact Deriv.toDerivExpr

theorem iff_deriv_on (hdom : ∃ δ > 0, Nbhd a δ ⊆ dom) :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) ↔
      Deriv ⟨f, dom⟩ a c := by
  rw [iff_derivExpr]
  exact ⟨Deriv.fromDerivExpr hdom, Deriv.toDerivExpr⟩

theorem toDerivExpr (h : DifferentialExpr f a =.
    c * (.dx : DifferentialExpr a)) : DerivExpr f a =. the c :=
  iff_derivExpr.mp h

theorem fromDerivExpr (h : DerivExpr f a =. the c) :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) :=
  iff_derivExpr.mpr h

theorem toDeriv (h : DifferentialExpr f a =.
    c * (.dx : DifferentialExpr a)) : Deriv (total f) a c :=
  iff_deriv.mp h

theorem fromDeriv (h : Deriv (total f) a c) :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) :=
  iff_deriv.mpr h

theorem toDerivOn (hdom : ∃ δ > 0, Nbhd a δ ⊆ dom)
    (h : DifferentialExpr f a =. c * (.dx : DifferentialExpr a)) :
    Deriv ⟨f, dom⟩ a c := (iff_deriv_on hdom).mp h

theorem fromDerivOn (h : Deriv ⟨f, dom⟩ a c) :
    DifferentialExpr f a =. c * (.dx : DifferentialExpr a) :=
  iff_derivExpr.mpr h.toDerivExpr

end DifferentialExpr

/-- A pointwise differential calculation on a set. -/
def DifferentialOn (s : Set ℝ) (f c : ℝ → ℝ) : Prop :=
  ∀ a ∈ s, DifferentialExpr f a =. c a * (.dx : DifferentialExpr a)

theorem differentialOn_iff {s : Set ℝ} {f c : ℝ → ℝ} :
    DifferentialOn s f c ↔ ∀ a ∈ s, Deriv (total f) a (c a) := by
  simp only [DifferentialOn, DifferentialExpr.iff_deriv]

/-- An explicit local context prevents accidentally mixing different base points. -/
class DifferentialContext where
  point : ℝ

macro "diff_at" a:term "=>" body:term : term => `(term|
  letI : DifferentialContext := ⟨$a⟩; $body)

abbrev differentialDx [ctx : DifferentialContext] : DifferentialExpr ctx.point := .dx
abbrev differentialD [ctx : DifferentialContext] (f : ℝ → ℝ) :
    DifferentialExpr ctx.point := DifferentialExpr f ctx.point

def scaleAt (a : ℝ) (f : ℝ → ℝ) (A : DifferentialExpr a) :
    DifferentialExpr a := f a * A

namespace DifferentialNotation
instance {a : ℝ} : HMul (ℝ → ℝ) (DifferentialExpr a) (DifferentialExpr a) :=
  ⟨scaleAt a⟩

theorem collect_function_coeff {a : ℝ} (f g : ℝ → ℝ) :
    (f * (.dx : DifferentialExpr a) + g * (.dx : DifferentialExpr a)) ≃ᵈ
      (f + g) * (.dx : DifferentialExpr a) := by
  change (f a * (.dx : DifferentialExpr a) + g a * (.dx : DifferentialExpr a)) ≃ᵈ
    ((f + g) a) * (.dx : DifferentialExpr a)
  simpa using DifferentialExpr.collect_dx (a := a) (f a) (g a)

scoped notation "dx" => differentialDx
scoped notation "d[" f "]" => differentialD f

end DifferentialNotation

end Calculus_21

@[gcongr]
theorem add_congr (hA : A =. B) {C E : DifferentialExpr a} (hC : C =. E) :
    A + C =. B + E := by
  rw [polyEq_iff_sem_subset] at hA hC ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some b =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using hA : A.Sem ⊆ {b})
    cases hd : E.eval with
    | none => simp [Sem, eval, hb, hd]
    | some d =>
      have hc := sem_some_iff.mp (by simpa [Sem, hd] using hC : C.Sem ⊆ {d})
      simp [Sem, eval, ha, hb, hc, hd]

@[gcongr]
theorem neg_congr (h : A =. B) : -A =. -B := by
  rw [polyEq_iff_sem_subset] at h ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some b =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using h : A.Sem ⊆ {b})
    simp [Sem, eval, ha, hb]

@[gcongr]
theorem sub_congr (hA : A =. B) {C E : DifferentialExpr a} (hC : C =. E) :
    A - C =. B - E := add_congr hA (neg_congr hC)
