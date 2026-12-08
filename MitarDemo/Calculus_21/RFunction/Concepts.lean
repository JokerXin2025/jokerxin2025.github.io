/-
    «Calculus_21».RFunction.Concepts
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».RFunction.Defs


#page title "Concepts of Real-Valued Function"

namespace Calculus_21.RFunction
variable (f : RFunction)


#page sub title "Minimum & Maximum"

/-- `m` is a minimum point of the real-valued function `f`. That is, `f m ≤ f x`
holds for all `x ∈ f.domain`. -/
def isMinimumPoint (m : f.domain) : Prop :=
  ∀ x ∈ f.domain, f m ≤ f x

decl_info isMinimumPoint {
  names := [{
    lang := zh, value := "最小值点"
  }],
  templates := [{
    label := "minimum", lang := zh, content :=
    template% { arg(1) "是函数" arg(0) "的最小值点" }
  }]
}

/-- `M` is a maximum point of the real-valued function `f`. That is, `f x ≤ f M`
holds for all `x ∈ f.domain`. -/
def isMaximumPoint (M : f.domain) : Prop :=
  ∀ x ∈ f.domain, f x ≤ f M

decl_info isMaximumPoint {
  names := [{
    lang := zh, value := "最大值点"
  }],
  templates := [{
    label := "maximum", lang := zh, content :=
    template% { arg(1) "是函数" arg(0) "的最大值点" }
  }]
}

/-- `m` is a minimum point of the real-valued function `f` on the set `A`. That
is, `f m ≤ f x` holds for all `x ∈ f.domain ∩ A`. -/
def isMinimumPointOn (A : Set ℝ) (m : f.domain) : Prop :=
  ∀ x ∈ f.domain ∩ A, f m ≤ f x

decl_info isMinimumPointOn {
  names := [{
    lang := zh, value := "在集合上的最小值点"
  }],
  templates := [{
    label := "minimum-on", lang := zh, content :=
    template% { arg(2) "是函数" arg(0) "在集合" arg(1) "上的最小值点" }
  }]
}

/-- `M` is a maximum point of the real-valued function `f` on the set `A`. That
is, `f x ≤ f M` holds for all `x ∈ f.domain ∩ A`. -/
def isMaximumPointOn (A : Set ℝ) (M : f.domain) : Prop :=
  ∀ x ∈ f.domain ∩ A, f x ≤ f M

decl_info isMaximumPointOn {
  names := [{
    lang := zh, value := "在集合上的最大值点"
  }],
  templates := [{
    label := "maximum-on", lang := zh, content :=
    template% { arg(2) "是函数" arg(0) "在集合" arg(1) "上的最大值点" }
  }]
}


#page sub title "Boundedness"

/-- The real-valued function `f` is bounded. -/
def isBounded : Prop :=
  ∃ M > 0, ∀ x, Real'.abs (f x) < M

decl_info isBounded {
  names := [{
    lang := zh, value := "有界"
  }],
  templates := [{
    label := "bounded", lang := zh, content :=
    template% { "函数" arg(0) "有界" }
  }]
}

/-- The real-valued function `f` is upper-bounded. -/
def isUpperBounded : Prop :=
  ∃ M > 0, ∀ x ∈ f.domain, f x < ↑M

decl_info isUpperBounded {
  names := [{
    lang := zh, value := "有上界"
  }],
  templates := [{
    label := "upper-bounded", lang := zh, content :=
    template% { "函数" arg(0) "有上界" }
  }]
}

/-- The real-valued function `f` is lower-bounded. -/
def isLowerBounded : Prop :=
  ∃ M > 0, ∀ x ∈ f.domain, f x > ↑(-M)

decl_info isLowerBounded {
  names := [{
    lang := zh, value := "有下界"
  }],
  templates := [{
    label := "upper-bounded", lang := zh, content :=
    template% { "函数" arg(0) "有下界" }
  }]
}

/-- The real-valued function `f` is locally bounded at `x₀`. -/
def isLocallyBounded (x₀ : ℝ) : Prop :=
  ∃ δ > 0, ∃ M > 0,
    ∀ x ∈ f.domain, x₀ - δ < x ∧ x < x₀ + δ → Real'.abs (f x) < ↑M

decl_info isLocallyBounded {
  names := [{
    lang := zh, value := "在某点局部有界"
  }],
  templates := [{
    label := "bounded-at", lang := zh, content :=
    template% { "函数" arg(0) "在" arg(1) "处局部有界" }
  }]
}

/-- The real-valued function `f` is locally bounded at negative infinity. -/
def isLocallyBoundedAtNegInfty : Prop :=
  ∃ M₁ > 0, ∃ M₂ > 0,
    ∀ x ∈ f.domain, x ∈ Iic (-M₁) → Real'.abs (f x) < ↑M₂

decl_info isLocallyBoundedAtNegInfty {
  names := [{
    lang := zh, value := "在负无穷局部有界"
  }],
  templates := [{
    label := "bounded-at", lang := zh, content :=
    template% { "函数" arg(0) "在负无穷处局部有界" }
  }]
}

/-- The real-valued function `f` is locally bounded at positive infinity. -/
def isLocallyBoundedAtPosInfty : Prop :=
  ∃ M₁ > 0, ∃ M₂ > 0,
    ∀ x ∈ f.domain, x ∈ Ici M₁ → Real'.abs (f x) < ↑M₂

decl_info isLocallyBoundedAtPosInfty {
  names := [{
    lang := zh, value := "在正无穷局部有界"
  }],
  templates := [{
    label := "bounded-at", lang := zh, content :=
    template% { "函数" arg(0) "在正无穷处局部有界" }
  }]
}

end Calculus_21.RFunction
