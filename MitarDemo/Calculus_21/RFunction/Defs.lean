/-
    «Calculus_21».RFunction.Defs
-/

import «Calculus_21».Prelude


namespace Calculus_21

/-- A real function with domain (reflecting from possibly undefined results). -/
abbrev RFunction := ℝ → ℝ'

decl_info RFunction {
  names := [{
    lang := zh, value := "实函数"
  }, {
    lang := en, value := "real function"
  }]
}

macro "rfun " x:ident " ↦ " body:term : term =>
  `((fun $x ↦ let $x : Real' := $x; $body : RFunction))

namespace RFunction
variable (f g : RFunction)

@[reducible]
def domain : Set ℝ :=
  {x | (f x).isDefined}

theorem domain_add
  : (f + g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.add_isDefined_iff

theorem domain_sub
  : (f - g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.sub_isDefined_iff

theorem domain_mul
  : (f * g).domain = f.domain ∩ g.domain
:= by ext x ; apply Real'.mul_isDefined_iff

@[simp]
theorem val_lt_val (x y : ℝ)
  : (x : ℝ') < (y : ℝ') ↔ x < y
:= script rfl

open Classical in
noncomputable def restrict (f : RFunction) (D : Set ℝ) : RFunction :=
  fun x ↦ if x ∈ D then f x else undef

#page theorem domain_restrict (f : RFunction) (D : Set ℝ)
  : (f.restrict D).domain = D ∩ f.domain
:= script
  unfold domain restrict Real'.isDefined
  by ext x
  cases_on x ∈ D
  · grind
  · grind

end RFunction

end Calculus_21
