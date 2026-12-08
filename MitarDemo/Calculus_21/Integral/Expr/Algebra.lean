/-
    «Calculus_21».Integral.Expr.Algebra
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Expr.Init

open IntegralValue


instance : Add IntegralValue where add
| the a, the b => the (a + b)
| the _, value => value
| value, the _ => value
| posInfty, posInfty => posInfty
| negInfty, negInfty => negInfty
| _, _ => unknown

instance : Neg IntegralValue where neg
| the a => the (-a)
| posInfty => negInfty
| negInfty => posInfty
| unbounded => unbounded
| oscillatory => oscillatory
| nonIntegrable => nonIntegrable
| unknown => unknown

instance : Sub IntegralValue := ⟨(· + -·)⟩

/-- Multiplication by zero records the integral of the zero integrand. -/
private noncomputable def scale (k : ℝ) (value : IntegralValue) : IntegralValue :=
  if k = 0 then the 0 else if 0 < k then value else -value

noncomputable instance : Mul IntegralValue where mul
| the a, the b => the (a * b)
| the a, value => scale a value
| value, the a => scale a value
| _, _ => unknown

namespace IntegralValue
variable {A : IntegralValue} {a b : ℝ}

theorem pe_the_iff
  : A =. the a ↔ A = the a
:= PolyCalc.pe_iff_eq (by constructor)

lemma the_add
  : (the a : IntegralValue) + the b = the (a + b)
:= rfl

lemma the_neg
  : - (the a : IntegralValue) = the (-a)
:= rfl

lemma the_sub
  : (the a : IntegralValue) - the b = the (a - b)
:= rfl

lemma the_mul
  : (the a : IntegralValue) * the b = the (a * b)
:= rfl

lemma zero_mul (value : IntegralValue)
  : the 0 * value = the 0
:= by
  cases value
  · exact congrArg the (MulZeroClass.zero_mul _)
  all_goals simp [HMul.hMul, Mul.mul, scale]

lemma mul_zero (value : IntegralValue)
  : value * the 0 = the 0
:= by
  cases value
  · exact congrArg the (MulZeroClass.mul_zero _)
  all_goals simp [HMul.hMul, Mul.mul, scale]

macro_rules
| `(tactic| expr_simp) => `(tactic| focus
  change (_ : IntegralValue) = _
  simp (discharger := auto_side_condition) only [
    PolySystemWithProperCtor.ctor,
    IntegralValue.the_neg,
    IntegralValue.the_add,
    IntegralValue.the_sub,
    IntegralValue.the_mul
  ]
  try rfl
)

variable {F : RFunction}

theorem toIntegralExpr {value : ℝ}
  : Integral F a b value → ∫_[a,b] F.map =. the value
:= fun h => IntegralValue.pe_the_iff.mpr (IntegralExpr.pe_finite_iff.mpr h.total)

theorem fromIntegralExpr {value : ℝ}
    (h_dom : Ioo' a b ⊆ F.domain)
  : ∫_[a,b] F.map =. the value → Integral F a b value
:= fun h => (IntegralExpr.finite_iff_of_domain h_dom).mp (IntegralValue.pe_the_iff.mp h)

end IntegralValue

example {a b : ℝ} (x : Set.Icc a b) : ∃ x : ℝ, x ∈ Set.Icc a b := ⟨x, x.2⟩
