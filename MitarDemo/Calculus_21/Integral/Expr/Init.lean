/-
    «Calculus_21».Integral.Expr.Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Integral.Defs

/-- Abstract results for definite integrals. The failure cases refer to the
absence of a finite proper Riemann integral, not to failure of an antiderivative. -/
inductive IntegralValue
| finite (a : ℝ)
| posInfty
| negInfty
/-- The integrand is unbounded on the open integration interval.
This does not assert divergence of an improper integral. -/
| unbounded
/-- The Riemann sums fail to converge through oscillation.
Oscillation of the integrand alone does not imply this result. -/
| oscillatory
/-- No finite proper integral exists; the cause is unspecified. -/
| nonIntegrable
| unknown

namespace IntegralValue

inductive fallbackCore : IntegralValue → IntegralValue → Prop
| pos_infty_nonIntegrable : fallbackCore .posInfty .nonIntegrable
| neg_infty_nonIntegrable : fallbackCore .negInfty .nonIntegrable
| unbounded_nonIntegrable : fallbackCore .unbounded .nonIntegrable
| oscillatory_nonIntegrable : fallbackCore .oscillatory .nonIntegrable
| unknown (A : IntegralValue) : fallbackCore A .unknown

def isProper : IntegralValue → Prop
| finite _  => True
| _         => False

instance : PolySystem IntegralValue where
  fallbackCore := fallbackCore

instance : PolySystemWithTop IntegralValue where
  top := .unknown
  terminal := fun A => PolyCalc.pe_of_fallbackCore <| .unknown A

instance : PolySystemWithProper IntegralValue where
  isProper := isProper
  rigid A B := fun h _ => by cases B <;> cases h <;> trivial

instance : PolySystemWithProperCtor IntegralValue ℝ where
  ctor := .finite
  ctor_isProper _ := by constructor

notation "pos_infty"  => IntegralValue.posInfty
notation "+∞"         => IntegralValue.posInfty
notation "neg_infty"  => IntegralValue.negInfty
notation "-∞"         => IntegralValue.negInfty
notation "non_integrable" => IntegralValue.nonIntegrable
notation "non_integrable" => IntegralValue.nonIntegrable

end IntegralValue

open Classical in
/-- Evaluate the proper Riemann integral, recording known nonintegrability.
The more specific failure constructors are reserved for future refinements
of the evaluator; this definition returns only `finite` or `nonIntegrable`. -/
noncomputable def IntegralExpr (f : ℝ → ℝ) (a b : ℝ) : IntegralValue :=
  if h : (total f).isIntegrableOn a b then the (choose h)
  else .nonIntegrable

notation "∫" "_[" a "," b "]" => (IntegralExpr · a b)

section
variable {F : RFunction} {f g : ℝ → ℝ} {a b k I₁ : ℝ}

open Classical in
theorem IntegralExpr.pe_finite_iff
  : ∫_[a,b] f = the I₁ ↔ Integral (total f) a b I₁
:= by
  beta_reduce
  unfold IntegralExpr
  split
  · rename_i h
    constructor
    · intro heq
      have hv := IntegralValue.finite.inj heq
      exact hv ▸ choose_spec h
    · intro hv
      exact congrArg the ((choose_spec h).unique hv)
  · rename_i h
    constructor
    · intro heq
      cases heq
    · intro hv
      exact (h ⟨I₁, hv⟩).elim

theorem IntegralExpr.nonIntegrable_iff
  : ∫_[a,b] f = .nonIntegrable ↔ ¬ (total f).isIntegrableOn a b
:= by
  beta_reduce
  unfold IntegralExpr
  split
  · rename_i h
    constructor
    · intro heq
      cases heq
    · exact fun hn => (hn h).elim
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩

open Classical in
theorem IntegralExpr.ne_unknown
  : ∫_[a,b] f ≠ unknown
:= by
  beta_reduce
  unfold IntegralExpr
  split <;> intro h <;> cases h

theorem IntegralExpr.finite_iff_of_domain
    (hdom : Ioo' a b ⊆ F.domain)
  : ∫_[a,b] F.map = the I₁ ↔ Integral F a b I₁
:= by
  rw [pe_finite_iff]
  exact ⟨fun h => h.congr hdom (fun _ _ => rfl), fun h => h.total⟩

end
