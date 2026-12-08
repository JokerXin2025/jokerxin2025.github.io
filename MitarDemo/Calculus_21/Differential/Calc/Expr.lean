/-
    «Calculus_21».Differential.Calc.Expr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Rules

noncomputable section

/-- An expression for a first-order differential at `a`. There is deliberately
no product of two differentials and no constructor for a coefficient: `c • dx`
already represents a known differential. -/
inductive DifferentialValue (a : ℝ) where
  | dx
  | deriv (f : ℝ → ℝ)
  | add (A B : DifferentialValue a)
  | neg (A : DifferentialValue a)
  | smul (c : ℝ) (A : DifferentialValue a)
  | unknown

namespace DifferentialValue

variable {a : ℝ}

instance : Add (DifferentialValue a) := ⟨.add⟩
instance : Neg (DifferentialValue a) := ⟨.neg⟩
instance : Sub (DifferentialValue a) := ⟨fun A B => A + -B⟩
instance : SMul ℝ (DifferentialValue a) := ⟨.smul⟩
instance : HMul ℝ (DifferentialValue a) (DifferentialValue a) := ⟨.smul⟩
instance : Zero (DifferentialValue a) := ⟨.smul 0 .dx⟩

/-- Only finite values of the existing derivative expression have a
differential coefficient. In particular divergence is never `0 * dx`. -/
def finitePart : LimitValue → Option ℝ
  | .finite c => some c
  | _ => none

def eval : DifferentialValue a → Option ℝ
  | .dx => some 1
  | .deriv f => finitePart (DerivExpr f a)
  | .add A B => do return (← eval A) + (← eval B)
  | .neg A => do return -(← eval A)
  | .smul c A => do return c * (← eval A)
  | .unknown => none

def Sem (A : DifferentialValue a) : Set ℝ :=
  match A.eval with
  | some c => {r | r = c}
  | none => Set.univ

instance : PolyCalc (DifferentialValue a) where
  fallbackCore A B := A.Sem ⊆ B.Sem
  «unknown» := .unknown

theorem polyEq_iff_sem_subset {A B : DifferentialValue a} :
    A =. B ↔ A.Sem ⊆ B.Sem := by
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

theorem sem_some_iff {A : DifferentialValue a} {c : ℝ} :
    A.Sem ⊆ {c} ↔ A.eval = some c := by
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

theorem result_iff {A : DifferentialValue a} {c : ℝ} :
    A =. c * (.dx : DifferentialValue a) ↔ A.eval = some c := by
  rw [polyEq_iff_sem_subset]
  simpa [Sem, eval] using (sem_some_iff (A := A) (c := c))

def Defined (A : DifferentialValue a) : Prop := ∃ c, A.eval = some c

/-- The coefficient in the existing limit-expression language. -/
def toCoeffExpr (A : DifferentialValue a) : LimitValue :=
  match A.eval with
  | some c => the c
  | none => LimitValue.unknownLimit

theorem coeffExpr_iff {A : DifferentialValue a} {c : ℝ} :
    A =. c * (.dx : DifferentialValue a) ↔ A.toCoeffExpr =. the c := by
  rw [result_iff, LimitValue.pe_finite_iff]
  cases h : A.eval <;> simp [toCoeffExpr, h]

/-- Equality of information, as opposed to the one-way calculation `=.`. -/
def Equiv (A B : DifferentialValue a) : Prop := A.eval = B.eval
infix:50 " ≃ᵈ " => Equiv

theorem equiv_iff {A B : DifferentialValue a} :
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
    (c * (.dx : DifferentialValue a)).eval = some c := by
  simp [eval]

theorem unknown_not_result (c : ℝ) :
    ¬ ((.unknown : DifferentialValue a) =. c * (.dx : DifferentialValue a)) := by
  rw [result_iff]
  simp [eval]

@[gcongr]
theorem smul_congr {A B : DifferentialValue a} (c : ℝ)
    (h : A =. B) : c * A =. c * B := by
  rw [polyEq_iff_sem_subset] at h ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some d =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using h : A.Sem ⊆ {d})
    simp [Sem, eval, ha, hb]

theorem zero_mul_defined {A : DifferentialValue a} (h : A.Defined) :
    (0 : ℝ) * A ≃ᵈ (0 : ℝ) * (.dx : DifferentialValue a) := by
  obtain ⟨c, hc⟩ := h
  simp [Equiv, eval, hc]

theorem sub_self_defined {A : DifferentialValue a} (h : A.Defined) :
    A - A ≃ᵈ (0 : ℝ) * (.dx : DifferentialValue a) := by
  obtain ⟨c, hc⟩ := h
  change (A + -A).eval = (((0 : ℝ) * (.dx : DifferentialValue a))).eval
  simp [eval, hc]

theorem collect_dx (p q : ℝ) :
    (p * (.dx : DifferentialValue a) + q * (.dx : DifferentialValue a)) ≃ᵈ
      (p + q) * (.dx : DifferentialValue a) := by
  simp [Equiv, eval]

theorem sub_dx (p q : ℝ) :
    (p * (.dx : DifferentialValue a) - q * (.dx : DifferentialValue a)) ≃ᵈ
      (p - q) * (.dx : DifferentialValue a) := by
  change (p * (.dx : DifferentialValue a) + -(q * (.dx : DifferentialValue a))).eval = _
  simp [eval, sub_eq_add_neg]

theorem smul_dx (p q : ℝ) :
    (p * (q * (.dx : DifferentialValue a))) ≃ᵈ
      (p * q) * (.dx : DifferentialValue a) := by
  simp [Equiv, eval, mul_assoc]

end DifferentialValue

/-- The differential of `f` at `a`, rather than the differential of its value. -/
def DifferentialExpr (f : ℝ → ℝ) (a : ℝ) : DifferentialValue a :=
  .deriv f

namespace DifferentialExpr

variable {a c : ℝ} {f : ℝ → ℝ} {dom : Set ℝ}

theorem iff_derivExpr :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) ↔
      DerivExpr f a =. the c := by
  rw [DifferentialValue.result_iff, DifferentialExpr]
  cases h : DerivExpr f a with
  | finite d =>
    simp only [DifferentialValue.eval, DifferentialValue.finitePart]
    rw [LimitValue.pe_finite_iff]
    simp only [h, LimitValue.finite.injEq, Option.some.injEq]
  | unknownLimit => simp [DifferentialValue.eval, DifferentialValue.finitePart,
      LimitValue.pe_finite_iff, h]
  | posInfty => simp [DifferentialValue.eval, DifferentialValue.finitePart,
      LimitValue.pe_finite_iff, h]
  | negInfty => simp [DifferentialValue.eval, DifferentialValue.finitePart,
      LimitValue.pe_finite_iff, h]
  | unsignedInfty => simp [DifferentialValue.eval, DifferentialValue.finitePart,
      LimitValue.pe_finite_iff, h]
  | divergence => simp [DifferentialValue.eval, DifferentialValue.finitePart,
      LimitValue.pe_finite_iff, h]

theorem coeffExpr_iff :
    (DifferentialExpr f a).toCoeffExpr =. the c ↔
      DerivExpr f a =. the c :=
  DifferentialValue.coeffExpr_iff.symm.trans iff_derivExpr

theorem iff_deriv :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) ↔
      Deriv (total f) a c := by
  rw [iff_derivExpr]
  constructor
  · exact Deriv.fromDerivExpr ⟨1, zero_lt_one, Set.subset_univ _⟩
  · exact Deriv.toDerivExpr

theorem iff_deriv_on (hdom : ∃ δ > 0, Nbhd a δ ⊆ dom) :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) ↔
      Deriv ⟨f, dom⟩ a c := by
  rw [iff_derivExpr]
  exact ⟨Deriv.fromDerivExpr hdom, Deriv.toDerivExpr⟩

theorem toDerivExpr (h : DifferentialExpr f a =.
    c * (.dx : DifferentialValue a)) : DerivExpr f a =. the c :=
  iff_derivExpr.mp h

theorem fromDerivExpr (h : DerivExpr f a =. the c) :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr h

theorem toDeriv (h : DifferentialExpr f a =.
    c * (.dx : DifferentialValue a)) : Deriv (total f) a c :=
  iff_deriv.mp h

theorem fromDeriv (h : Deriv (total f) a c) :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) :=
  iff_deriv.mpr h

theorem toDerivOn (hdom : ∃ δ > 0, Nbhd a δ ⊆ dom)
    (h : DifferentialExpr f a =. c * (.dx : DifferentialValue a)) :
    Deriv ⟨f, dom⟩ a c := (iff_deriv_on hdom).mp h

theorem fromDerivOn (h : Deriv ⟨f, dom⟩ a c) :
    DifferentialExpr f a =. c * (.dx : DifferentialValue a) :=
  iff_derivExpr.mpr h.toDerivExpr

end DifferentialExpr

/-- A pointwise differential calculation on a set. -/
def DifferentialOn (s : Set ℝ) (f c : ℝ → ℝ) : Prop :=
  ∀ a ∈ s, DifferentialExpr f a =. c a * (.dx : DifferentialValue a)

theorem differentialOn_iff {s : Set ℝ} {f c : ℝ → ℝ} :
    DifferentialOn s f c ↔ ∀ a ∈ s, Deriv (total f) a (c a) := by
  simp only [DifferentialOn, DifferentialExpr.iff_deriv]

/-- An explicit local context prevents accidentally mixing different base points. -/
class DifferentialContext where
  point : ℝ

macro "diff_at" a:term "=>" body:term : term => `(term|
  letI : DifferentialContext := ⟨$a⟩; $body)

abbrev differentialDx [ctx : DifferentialContext] : DifferentialValue ctx.point := .dx
abbrev differentialD [ctx : DifferentialContext] (f : ℝ → ℝ) :
    DifferentialValue ctx.point := DifferentialExpr f ctx.point

def scaleAt (a : ℝ) (f : ℝ → ℝ) (A : DifferentialValue a) :
    DifferentialValue a := f a * A

namespace DifferentialNotation
instance {a : ℝ} : HMul (ℝ → ℝ) (DifferentialValue a) (DifferentialValue a) :=
  ⟨scaleAt a⟩

theorem collect_function_coeff {a : ℝ} (f g : ℝ → ℝ) :
    (f * (.dx : DifferentialValue a) + g * (.dx : DifferentialValue a)) ≃ᵈ
      (f + g) * (.dx : DifferentialValue a) := by
  change (f a * (.dx : DifferentialValue a) + g a * (.dx : DifferentialValue a)) ≃ᵈ
    ((f + g) a) * (.dx : DifferentialValue a)
  simpa using DifferentialValue.collect_dx (a := a) (f a) (g a)

scoped notation "dx" => differentialDx
scoped notation "d[" f "]" => differentialD f
end DifferentialNotation

end
