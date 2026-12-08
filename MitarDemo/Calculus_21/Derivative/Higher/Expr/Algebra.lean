/-
    «Calculus_21».Derivative.Higher.Expr.Algebra
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Init


/-! # Operations on Higher Derivative Expressions -/

namespace NthDerivValue
open scoped NthDerivValue

instance : Add NthDerivValue where add
| the a, the b  => the (a + b)
| _, _          => unknown

instance : Neg NthDerivValue where neg
| the a   => the (-a)
| null    => null
| unknown => unknown

instance : Sub NthDerivValue := ⟨(· + -·)⟩

instance : Mul NthDerivValue where mul
| the a, the b  => the (a * b)
| _, _          => unknown

instance : SMul ℝ NthDerivValue where smul
| k, the a => the (k * a)
| _, _ => unknown

variable {a b k : ℝ}

theorem exists_add_exists
  : the a + the b = the (a + b)
:= rfl

theorem exists_neg
  : - (the a) = the (-a)
:= rfl

theorem notExists_neg
  : -null = null
:= rfl

theorem unknown_neg
  : -unknown = unknown
:= rfl

theorem exists_sub_exists
  : the a - the b = the (a - b)
:= rfl

theorem exists_mul_exists
  : the a * the b = the (a * b)
:= rfl

theorem smul_exists
  : k • the a = the (k * a)
:= rfl

theorem smul_notExists
  : k • null = unknown
:= rfl

theorem smul_unknown
  : k • unknown = unknown
:= rfl

theorem add_notExists (A : NthDerivValue)
  : A + null = unknown
:= by cases A <;> rfl

theorem notExists_add (A : NthDerivValue)
  : null + A = unknown
:= rfl

theorem add_unknown (A : NthDerivValue)
  : A + unknown = unknown
:= by cases A <;> rfl

theorem unknown_add (A : NthDerivValue)
  : unknown + A = unknown
:= rfl

theorem mul_notExists (A : NthDerivValue)
  : A * null = unknown
:= by cases A <;> rfl

theorem notExists_mul (A : NthDerivValue)
  : null * A = unknown
:= rfl

theorem mul_unknown (A : NthDerivValue)
  : A * unknown = unknown
:= by cases A <;> rfl

theorem unknown_mul (A : NthDerivValue)
  : unknown * A = unknown
:= rfl

macro_rules
| `(tactic| expr_simp) => `(tactic|
  focus
    simp (discharger := first | assumption | positivity | grind) only [

    ]
)

end NthDerivValue
