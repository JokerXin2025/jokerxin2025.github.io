/-
    «Calculus_21».Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import ProofScript
import Aesop.Frontend.Command
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.DefEqTransformations

--==============================================================================--


/-- The `λk.f` notation represents the eta-expansion `fun k ↦ f k`. -/
notation:max "λk." f:max => fun k ↦ f k

/-- The `λn.f` notation represents the eta-expansion `fun n ↦ f n`. -/
notation:max "λn." f:max => fun n ↦ f n

/-- The `λx.f` notation represents the eta-expansion `fun x ↦ f x`. -/
notation:max "λx." f:max => fun x ↦ f x


@[inherit_doc] notation:10000 n "!" => Nat.factorial n

decl_info Real.pi {
  names := [ zh => "圆周率" ; en => "Pi" ],
  templates := [
    "common" => template%:100 ${ r"\pi" }$
  ]
}

/-- The constant e, the base of the natural logarithm. -/
@[reducible] noncomputable
def exp1 : ℝ := Real.exp 1

decl_info exp1 {
  names := [ zh => "自然常数" ; en => "e" ],
  templates := [
    "common" => template%:100 ${ r"\mathrm e" }$
  ]
}

/-- The open interval `(a, b)`. -/
@[reducible]
def Ioo (a b : ℝ) : Set ℝ := Set.Ioo a b

decl_info Ioo {
  names := [ zh => "开区间" ],
  templates := [
    "common" => template% ${ r"\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
  ]
}

/-- The closed interval `[a, b]`. -/
@[reducible]
def Icc (a b : ℝ) : Set ℝ := Set.Icc a b

decl_info Icc {
  names := [ zh => "闭区间" ],
  templates := [
    "common" => template% ${ r"\left[" arg(0) r"\,,\," arg(1) r"\right]" }$
  ]
}

/-- The half-open interval `(a, b]`. -/
@[reducible]
def Ioc (a b : ℝ) : Set ℝ := Set.Ioc a b

decl_info Ioc {
  names := [ zh => "左开右闭区间" ],
  templates := [
    "common" => template% ${ r"\left(" arg(0) r"\,,\," arg(1) r"\right]" }$
  ]
}

/-- The half-open interval `[a, b)`. -/
@[reducible]
def Ico (a b : ℝ) : Set ℝ := Set.Ico a b

decl_info Ico {
  names := [ zh => "左闭右开区间" ],
  templates := [
    "common" => template% ${ r"\left[" arg(0) r"\,,\," arg(1) r"\right)" }$
  ]
}

/-- The interval `(-∞, b)`. -/
@[reducible]
def Iio (b : ℝ) : Set ℝ := Set.Iio b

decl_info Iio {
  names := [ zh => "左无穷右开区间" ],
  templates := [
    "common" => template% ${ r"\left(-\infty\,,\," arg(0) r"\right)" }$
  ]
}

/-- The interval `(-∞, b]`. -/
@[reducible]
def Iic (b : ℝ) : Set ℝ := Set.Iic b

decl_info Iic {
  names := [ zh => "左无穷右闭区间" ],
  templates := [
    "common" => template% ${ r"\left(-\infty\,,\," arg(0) r"\right]" }$
  ]
}

/-- The interval `(a, +∞)`. -/
@[reducible]
def Ioi (a : ℝ) : Set ℝ := Set.Ioi a

decl_info Ioi {
  names := [ zh => "左开右无穷区间" ],
  templates := [
    "common" => template% ${ r"\left(" arg(0) r"\,,\,+\infty\right)" }$
  ]
}

/-- The interval `[a, +∞)`. -/
@[reducible]
def Ici (a : ℝ) : Set ℝ := Set.Ici a

decl_info Ici {
  names := [ zh => "左闭右无穷区间" ],
  templates := [
    "common" => template% ${ r"\left[" arg(0) r"\,,\,+\infty\right)" }$
  ]
}

/-- The entire real line. -/
@[reducible]
def Iii : Set ℝ := Set.univ

decl_info Iii {
  names := [ zh => "实直线" ],
  templates := [
    "bbR" => template% ${ r"\mathbb R" }$
    "interval" => template% ${ r"\left(-\infty\,,\,+\infty\right)" }$
  ]
}

section
variable {a b δ x₀ x : ℝ} {P : ℝ → Prop}

#page lemma mem_Ioo
  : x ∈ Ioo a b ↔ a < x ∧ x < b
:= Set.mem_Ioo

#page lemma mem_Icc
  : x ∈ Icc a b ↔ a ≤ x ∧ x ≤ b
:= Set.mem_Icc

#page lemma mem_Ioc
  : x ∈ Ioc a b ↔ a < x ∧ x ≤ b
:= Set.mem_Ioc

#page lemma mem_Ico
  : x ∈ Ico a b ↔ a ≤ x ∧ x < b
:= Set.mem_Ico

#page lemma mem_Iio
  : x ∈ Iio b ↔ x < b
:= Set.mem_Iio

#page lemma mem_Iic
  : x ∈ Iic b ↔ x ≤ b
:= Set.mem_Iic

#page lemma mem_Ioi
  : x ∈ Ioi a ↔ a < x
:= Set.mem_Ioi

#page lemma mem_Ici
  : x ∈ Ici a ↔ a ≤ x
:= Set.mem_Ici

#page lemma mem_Iii
  : ∀ x, x ∈ Iii
:= Set.mem_univ

#page lemma mem_Ioi_max_left
  : x ∈ Ioi (max a b) → x ∈ Ioi a
:= (lt_of_le_of_lt (le_max_left a b) ·)

#page lemma mem_Ioi_max_right
  : x ∈ Ioi (max a b) → x ∈ Ioi b
:= (lt_of_le_of_lt (le_max_right a b) ·)

#page lemma mem_Iio_neg_max_left
  : x ∈ Iio (-max a b) → x ∈ Iio (-a)
:= (lt_of_lt_of_le · <| neg_le_neg <| le_max_left a b)

#page lemma mem_Iio_neg_max_right
  : x ∈ Iio (-max a b) → x ∈ Iio (-b)
:= (lt_of_lt_of_le · <| neg_le_neg <| le_max_right a b)

#page lemma subset_Iii
  : ∀ S, S ⊆ Iii
:= Set.subset_univ

#page lemma mem_setOf_eq
  : (x ∈ {a | P a}) = P x
:= Set.mem_setOf_eq

end

macro "as_mathlib" : tactic => `(tactic| unfold e π at *)

macro "auto_side_condition" : tactic => `(tactic|
  focus
    repeat any_goals apply And.intro
    all_goals try as_mathlib
    all_goals try solve
    | trivial
    | tauto
    | positivity
    | norm_num
    | nlinarith
)

macro "elementary_simp" : tactic => `(tactic|
  simp (discharger := positivity) only [
    add_zero, zero_add, mul_one, one_mul, mul_zero, zero_mul,
    sub_self, sub_zero, zero_sub, neg_neg,
    add_neg_cancel, neg_add_cancel, add_sub_cancel_left, add_sub_cancel_right,
    sub_add_cancel, sub_sub_cancel,
    div_one, zero_div, div_zero, div_self,
    inv_zero, inv_one, inv_inv, mul_inv_cancel₀, inv_mul_cancel₀,
    inv_mul_cancel_left₀, mul_inv_cancel_right₀,
    pow_zero, pow_one, zero_pow, one_pow,
    zpow_zero, zpow_one, zpow_natCast,
    abs_zero, abs_one, abs_neg, abs_abs, abs_of_nonneg, abs_of_nonpos,
    sq_abs, abs_pow, abs_inv, abs_mul, abs_div,
    abs_nonneg, sq_nonneg,
    min_self, max_self, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
    Real.sin_zero, Real.cos_zero, Real.tan_zero,
    Real.sin_neg, Real.cos_neg, Real.tan_neg,
    Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.cos_two_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two, Real.tan_pi_div_two,
    Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four,
    Real.sin_pi_div_six, Real.cos_pi_div_six,
    Real.sin_add_pi, Real.sin_sub_pi, Real.sin_pi_sub,
    Real.cos_add_pi, Real.cos_sub_pi, Real.cos_pi_sub,
    Real.sin_add_two_pi, Real.sin_sub_two_pi,
    Real.cos_add_two_pi, Real.cos_sub_two_pi,
    Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_pi_div_two_sub,
    Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two, Real.cos_pi_div_two_sub,
    Real.sin_nat_mul_pi, Real.sin_int_mul_pi,
    Real.cos_nat_mul_pi, Real.cos_int_mul_pi,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_int_mul_two_pi,
    Real.sin_sub_nat_mul_two_pi, Real.sin_sub_int_mul_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.cos_add_int_mul_two_pi,
    Real.cos_sub_nat_mul_two_pi, Real.cos_sub_int_mul_two_pi,
    Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq,
    Real.exp_zero, Real.exp_pos, Real.exp_ne_zero,
    Real.log_zero, Real.log_one, Real.log_exp, Real.exp_log,
    Real.exp_log_eq_abs, Real.log_abs, Real.log_neg_eq_log,
    Real.logb_zero, Real.logb_one, Real.logb_abs, Real.logb_abs_base,
    Real.logb_neg_eq_logb, Real.logb_rpow, Real.rpow_logb,
    Real.sqrt_zero, Real.sqrt_one, Real.sqrt_eq_zero_of_nonpos,
    Real.sqrt_sq_eq_abs, Real.sqrt_mul_self_eq_abs,
    Real.sq_sqrt, Real.mul_self_sqrt, Real.sqrt_nonneg,
    Real.sqrt_div_self,
    Real.rpow_zero, Real.rpow_one, Real.one_rpow, Real.zero_rpow,
    Real.rpow_natCast, Real.rpow_intCast, Real.rpow_two, Real.rpow_neg_one,
    Real.rpow_rpow_inv, Real.rpow_inv_rpow,
    Real.pow_rpow_inv_natCast, Real.rpow_inv_natCast_pow,
    Real.arcsin_zero, Real.arcsin_one, Real.arcsin_neg_one, Real.arcsin_neg,
    Real.arccos_zero, Real.arccos_one, Real.arccos_neg_one,
    Real.arctan_zero, Real.arctan_one, Real.arctan_neg,
    Real.sin_arcsin, Real.arcsin_sin, Real.cos_arccos, Real.arccos_cos,
    Real.tan_arctan, Real.arctan_tan,
    Real.sinh_zero, Real.cosh_zero, Real.tanh_zero,
    Real.sinh_neg, Real.cosh_neg, Real.tanh_neg, Real.cosh_abs,
    Real.cosh_sq_sub_sinh_sq,
    Real.arsinh_zero, Real.arsinh_neg, Real.sinh_arsinh, Real.arsinh_sinh,
    Real.arcosh_zero, Real.cosh_arcosh, Real.arcosh_cosh,
    Real.artanh_zero, Real.tanh_artanh, Real.artanh_tanh,
    abs_of_nonneg, abs_of_nonpos, div_self, mul_inv_cancel₀, inv_mul_cancel₀,
    Real.exp_log, Real.sq_sqrt, Real.mul_self_sqrt
  ]
)

macro "auto_solver" : tactic => `(tactic|
  focus
    repeat any_goals apply And.intro
    all_goals try beta_reduce
    all_goals try dsimp only [id_eq]
    all_goals try as_mathlib
    all_goals try elementary_simp
    all_goals try field_simp (discharger :=
      first
      | field_simp_discharge
      | norm_cast; omega
      | auto_side_condition
    )
    all_goals try solve
    | trivial
    | tauto
    | tauto_set
    | positivity
    | norm_num
    | grind
)



script_macro apply! "apply" h:term => `(tactic|
  apply $h
)

export Finset (range)
