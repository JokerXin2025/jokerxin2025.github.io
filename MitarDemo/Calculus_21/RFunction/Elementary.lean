import «Calculus_21».RFunction.Defs


namespace Calculus_21

/-- The constant function. -/
noncomputable def Const (C : ℝ) : RFunction :=
  rfun x ↦ C

/-- The identity function. -/
noncomputable def Ident : RFunction :=
  rfun x ↦ x

/-- The absolute value function. -/
noncomputable def Abs : RFunction :=
  rfun x ↦ Real'.abs x

/-- The square root function. -/
noncomputable def Sqrt : RFunction :=
  rfun x ↦ Real'.sqrt x

/-- The power function. -/
noncomputable def Power (a : ℝ) : RFunction :=
  rfun x ↦ x ^ (a : ℝ')

/-- The natural exponential function. -/
noncomputable def Exp : RFunction :=
  rfun x ↦ (exp1 : ℝ') ^ x

/-- The exponential function with base `b`. -/
noncomputable def Expb (b : ℝ) : RFunction :=
  rfun x ↦ (b : ℝ') ^ x

/-- The natural logarithm function. -/
noncomputable def Log : RFunction :=
  rfun x ↦ Real'.log x

/-- The logarithm function with base `b`. -/
noncomputable def Logb (b : ℝ) : RFunction :=
  rfun x ↦ Real'.logb b x

/-- The sine function. -/
noncomputable def Sin : RFunction :=
  rfun x ↦ Real'.sin x

/-- The cosine function. -/
noncomputable def Cos : RFunction :=
  rfun x ↦ Real'.cos x

/-- The tangent function. -/
noncomputable def Tan : RFunction :=
  rfun x ↦ Real'.tan x

/-- The cotangent function. -/
noncomputable def Cot : RFunction :=
  rfun x ↦ Real'.cot x

/-- The secant function. -/
noncomputable def Sec : RFunction :=
  rfun x ↦ Real'.sec x

/-- The cosecant function. -/
noncomputable def Csc : RFunction :=
  rfun x ↦ Real'.csc x

/-- The hyperbolic sine function. -/
noncomputable def Sinh : RFunction :=
  rfun x ↦ Real'.sinh x

/-- The hyperbolic cosine function. -/
noncomputable def Cosh : RFunction :=
  rfun x ↦ Real'.cosh x

/-- The hyperbolic tangent function. -/
noncomputable def Tanh : RFunction :=
  rfun x ↦ Real'.tanh x

/-- The hyperbolic cotangent function. -/
noncomputable def Coth : RFunction :=
  rfun x ↦ Real'.coth x

/-- The hyperbolic secant function. -/
noncomputable def Sech : RFunction :=
  rfun x ↦ Real'.sech x

/-- The hyperbolic cosecant function. -/
noncomputable def Csch : RFunction :=
  rfun x ↦ Real'.csch x

/-- The inverse sine function. -/
noncomputable def Arcsin : RFunction :=
  rfun x ↦ Real'.arcsin x

/-- The inverse cosine function. -/
noncomputable def Arccos : RFunction :=
  rfun x ↦ Real'.arccos x

/-- The inverse tangent function. -/
noncomputable def Arctan : RFunction :=
  rfun x ↦ Real'.arctan x

/-- The inverse cotangent function. -/
noncomputable def Arccot : RFunction :=
  rfun x ↦ Real'.arccot x

/-- The inverse secant function. -/
noncomputable def Arcsec : RFunction :=
  rfun x ↦ Real'.arcsec x

/-- The inverse cosecant function. -/
noncomputable def Arccsc : RFunction :=
  rfun x ↦ Real'.arccsc x

/-- The floor function. -/
noncomputable def Floor : RFunction :=
  rfun x ↦ Real'.floor x

/-- The ceil function. -/
noncomputable def Ceil : RFunction :=
  rfun x ↦ Real'.ceil x

end Calculus_21
