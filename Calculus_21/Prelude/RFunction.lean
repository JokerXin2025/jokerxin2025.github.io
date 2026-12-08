/-
    «Calculus_21».Prelude.RFunction
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Prelude.Real'


namespace Calculus_21

/-- A real function with domain. -/
abbrev RFunction := ℝ → ℝ'

decl_info RFunction {
  names := [ zh => "实函数" ; en => "real function" ]
}

inductive Core : ℝ' → ℝ' → Prop

instance : PolySystem ℝ' where
  fallbackCore := Core

derive_poly_system RFunction

-- TODO: remove the «» notation
/-- Exclusive syntax for anonymous RFunctions, where the binder is automatically
coerced into `ℝ'`.

Examples:
```lean
#check rfun x ↦ x ^ x
#check rfun x ↦ Real'.log x + (2 : ℝ') * x
```
-/
macro "rfun " x:ident " ↦ " «body»:term : term =>
  `((fun $x ↦ let $x : ℝ' := $x; $body : RFunction))

instance : Coe RFunction (ℝ' → ℝ') where coe
| f, .val x => f x
| _, _      => undef

/-- The `⇧` notation represents the coercion from `RFunction` (namely `ℝ → ℝ'`) to
`ℝ' → ℝ'`. This is useful when expressing composite RFunctions like `⇧f ∘ g`. -/
notation:max "⇧" f:max => ((f : RFunction) : (ℝ' → ℝ'))

namespace RFunction
variable (f g : RFunction)

/-- The RFunction `f`'s domain. -/
@[reducible]
#page def domain : Set ℝ :=
  {x | (f x).isDefined}

decl_info domain {
  names := [ zh => "定义域" ; en => "domain" ],
  templates := [
    "D" => template%:95 ${ r"D_{" arg!(0) r"}" }$
    "domain" | zh =>
      template% { arg(0) "的定义域" }
    "domain" | en =>
      template% { "the domain of" arg(0) }
  ]
}

#page theorem domain_add
  : (f + g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.add_isDefined_iff

#page theorem domain_sub
  : (f - g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.sub_isDefined_iff

#page theorem domain_mul
  : (f * g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.mul_isDefined_iff

@[simp]
theorem val_lt_val (x y : ℝ)
  : (x : ℝ') < (y : ℝ') ↔ x < y
:= script rfl

open Classical in
/-- The restriction of the RFunction `f` to the set `D`. -/
noncomputable def restrict (D : Set ℝ) : RFunction :=
  fun x ↦ if x ∈ D then f x else undef

#page theorem domain_restrict (D : Set ℝ)
  : (f.restrict D).domain = D ∩ f.domain
:= script
  unfold domain restrict Real'.isDefined
  by ext x
  cases_on x ∈ D
  · by grind
  · by grind

#page sub title "Concepts of Real-Valued Function"

#page sub sub title "Minimum & Maximum"

/-- `m` is a minimum point of the real-valued function `f`. That is, `f m ≤ f x`
holds for all `x ∈ f.domain`. -/
#page def isMinimumPoint (m : f.domain) : Prop :=
  ∀ x ∈ f.domain, f m ≤ f x

decl_info isMinimumPoint {
  names := [
    zh => "最小值点"
  ],
  templates := [
    "minimum" | zh => template% { arg(1) "是函数" arg(0) "的最小值点" }
  ]
}

/-- `M` is a maximum point of the real-valued function `f`. That is, `f x ≤ f M`
holds for all `x ∈ f.domain`. -/
#page def isMaximumPoint (M : f.domain) : Prop :=
  ∀ x ∈ f.domain, f x ≤ f M

decl_info isMaximumPoint {
  names := [
    zh => "最大值点"
  ],
  templates := [
    "maximum" | zh => template% { arg(1) "是函数" arg(0) "的最大值点" }
  ]
}

/-- `m` is a minimum point of the real-valued function `f` on the set `A`. That
is, `f m ≤ f x` holds for all `x ∈ f.domain ∩ A`. -/
#page def isMinimumPointOn (A : Set ℝ) (m : f.domain) : Prop :=
  ∀ x ∈ f.domain ∩ A, f m ≤ f x

decl_info isMinimumPointOn {
  names := [
    zh => "在集合上的最小值点"
  ],
  templates := [
    "minimum-on" | zh =>
      template% { arg(2) "是函数" arg(0) "在集合" arg(1) "上的最小值点" }
  ]
}

/-- `M` is a maximum point of the real-valued function `f` on the set `A`. That
is, `f x ≤ f M` holds for all `x ∈ f.domain ∩ A`. -/
#page def isMaximumPointOn (A : Set ℝ) (M : f.domain) : Prop :=
  ∀ x ∈ f.domain ∩ A, f x ≤ f M

decl_info isMaximumPointOn {
  names := [
    zh => "在集合上的最大值点"
  ],
  templates := [
    "maximum-on" | zh =>
      template% { arg(2) "是函数" arg(0) "在集合" arg(1) "上的最大值点" }
  ]
}


#page sub sub title "Boundedness"

/-- The real-valued function `f` is bounded. -/
#page def isBounded : Prop :=
  ∃ M > 0, ∀ x, Real'.abs (f x) < M

decl_info isBounded {
  names := [
    zh => "有界"
  ],
  templates := [
    "bounded" | zh => template% { "函数" arg(0) "有界" }
  ]
}

/-- The real-valued function `f` is upper-bounded. -/
#page def isUpperBounded : Prop :=
  ∃ M > 0, ∀ x ∈ f.domain, f x < ↑M

decl_info isUpperBounded {
  names := [
    zh => "有上界"
  ],
  templates := [
    "upper-bounded" | zh => template% { "函数" arg(0) "有上界" }
  ]
}

/-- The real-valued function `f` is lower-bounded. -/
#page def isLowerBounded : Prop :=
  ∃ M > 0, ∀ x ∈ f.domain, f x > ↑(-M)

decl_info isLowerBounded {
  names := [
    zh => "有下界"
  ],
  templates := [
    "upper-bounded" | zh => template% { "函数" arg(0) "有下界" }
  ]
}

/-- The real-valued function `f` is locally bounded at `x₀`. -/
#page def isLocallyBounded (x₀ : ℝ) : Prop :=
  ∃ δ > 0, ∃ M > 0,
    ∀ x ∈ f.domain, x₀ - δ < x ∧ x < x₀ + δ → Real'.abs (f x) < ↑M

decl_info isLocallyBounded {
  names := [
    zh => "在某点局部有界"
  ],
  templates := [
    "bounded-at" | zh => template% { "函数" arg(0) "在" arg(1) "处局部有界" }
  ]
}

/-- The real-valued function `f` is locally bounded at negative infinity. -/
#page def isLocallyBoundedAtNegInfty : Prop :=
  ∃ M₁ > 0, ∃ M₂ > 0,
    ∀ x ∈ f.domain, x ∈ Iic (-M₁) → Real'.abs (f x) < ↑M₂

decl_info isLocallyBoundedAtNegInfty {
  names := [
    zh => "在负无穷局部有界"
  ],
  templates := [
    "bounded-at" | zh => template% { "函数" arg(0) "在负无穷处局部有界" }
  ]
}

/-- The real-valued function `f` is locally bounded at positive infinity. -/
#page def isLocallyBoundedAtPosInfty : Prop :=
  ∃ M₁ > 0, ∃ M₂ > 0,
    ∀ x ∈ f.domain, x ∈ Ici M₁ → Real'.abs (f x) < ↑M₂

decl_info isLocallyBoundedAtPosInfty {
  names := [
    zh => "在正无穷局部有界"
  ],
  templates := [
    "bounded-at" | zh => template% { "函数" arg(0) "在正无穷处局部有界" }
  ]
}

end RFunction

noncomputable section

#page sub title "Elementary Functions"

/-- The constant function `C`. -/
@[reducible]
#page def Const (C : ℝ) : RFunction :=
  rfun x ↦ C

/-- The identity function. -/
@[reducible]
#page def Ident : RFunction :=
  rfun x ↦ x

/-- The absolute value function. -/
@[reducible]
#page def Abs : RFunction :=
  rfun x ↦ Real'.abs x

/-- The square root function. -/
@[reducible]
#page def Sqrt : RFunction :=
  rfun x ↦ Real'.sqrt x

/-- The `a`-th power function. -/
@[reducible]
#page def Power (a : ℝ) : RFunction :=
  rfun x ↦ x ^ (a : ℝ')

/-- The natural exponential function. -/
@[reducible]
#page def Exp : RFunction :=
  rfun x ↦ ↑exp1 ^ x

/-- The exponential function with base `a`. -/
@[reducible]
#page def Expb (a : ℝ) : RFunction :=
  rfun x ↦ ↑a ^ x

/-- The natural logarithm function. -/
@[reducible]
#page def Log : RFunction :=
  rfun x ↦ Real'.log x

/-- The logarithm function with base `a`. -/
@[reducible]
#page def Logb (a : ℝ) : RFunction :=
  rfun x ↦ Real'.logb a x

/-- The sine function. -/
@[reducible]
#page def Sin : RFunction :=
  rfun x ↦ Real'.sin x

/-- The cosine function. -/
@[reducible]
#page def Cos : RFunction :=
  rfun x ↦ Real'.cos x

/-- The tangent function. -/
@[reducible]
#page def Tan : RFunction :=
  rfun x ↦ Real'.tan x

/-- The cotangent function. -/
@[reducible]
#page def Cot : RFunction :=
  rfun x ↦ Real'.cot x

/-- The secant function. -/
@[reducible]
#page def Sec : RFunction :=
  rfun x ↦ Real'.sec x

/-- The cosecant function. -/
@[reducible]
#page def Csc : RFunction :=
  rfun x ↦ Real'.csc x

/-- The hyperbolic sine function. -/
@[reducible]
#page def Sinh : RFunction :=
  rfun x ↦ Real'.sinh x

/-- The hyperbolic cosine function. -/
@[reducible]
#page def Cosh : RFunction :=
  rfun x ↦ Real'.cosh x

/-- The hyperbolic tangent function. -/
@[reducible]
#page def Tanh : RFunction :=
  rfun x ↦ Real'.tanh x

/-- The hyperbolic cotangent function. -/
@[reducible]
#page def Coth : RFunction :=
  rfun x ↦ Real'.coth x

/-- The hyperbolic secant function. -/
@[reducible]
#page def Sech : RFunction :=
  rfun x ↦ Real'.sech x

/-- The hyperbolic cosecant function. -/
@[reducible]
#page def Csch : RFunction :=
  rfun x ↦ Real'.csch x

/-- The inverse sine function. -/
@[reducible]
#page def Arcsin : RFunction :=
  rfun x ↦ Real'.arcsin x

/-- The inverse cosine function. -/
@[reducible]
#page def Arccos : RFunction :=
  rfun x ↦ Real'.arccos x

/-- The inverse tangent function. -/
@[reducible]
#page def Arctan : RFunction :=
  rfun x ↦ Real'.arctan x

/-- The inverse cotangent function. -/
@[reducible]
#page def Arccot : RFunction :=
  rfun x ↦ Real'.arccot x

/-- The inverse secant function. -/
@[reducible]
#page def Arcsec : RFunction :=
  rfun x ↦ Real'.arcsec x

/-- The inverse cosecant function. -/
@[reducible]
#page def Arccsc : RFunction :=
  rfun x ↦ Real'.arccsc x

/-- The floor function. -/
@[reducible]
#page def Floor : RFunction :=
  rfun x ↦ Real'.floor x

/-- The ceil function. -/
@[reducible]
#page def Ceil : RFunction :=
  rfun x ↦ Real'.ceil x

end

end Calculus_21
