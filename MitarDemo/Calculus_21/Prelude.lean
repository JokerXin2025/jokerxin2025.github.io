/-
    «Calculus_21».Prelude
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

/-! # Real Expression `Real'` -/

noncomputable section

/-- A real number expression (possibly undefined). -/
inductive Real' where
| val (_ : ℝ)
| undef
deriving DecidableEq

notation "ℝ'" => Real'
notation "undef" => Real'.undef

decl_info wrapper Real'.val 0
decl_info Real'.undef {
  names := [{
    lang := zh, value := "无定义"
  }, {
    lang := en, value := "undefined"
  }]
}

instance : Coe ℝ ℝ' := ⟨Real'.val⟩
instance (n : ℕ) : OfNat ℝ' n := ⟨Real'.val n⟩

namespace Real'

/-! ## Operators -/

def add : ℝ' → ℝ' → ℝ'
| .val x, .val y  => ↑(x + y)
| _, _            => undef

def neg : ℝ' → ℝ'
| .val x  => ↑(-x)
| .undef  => undef

def sub : ℝ' → ℝ' → ℝ'
| .val x, .val y  => ↑(x - y)
| _, _            => undef

def mul : ℝ' → ℝ' → ℝ'
| .val x, .val y  => ↑(x * y)
| _, _            => undef

def inv : ℝ' → ℝ'
| .val x  => if x = 0 then undef else ↑x⁻¹
| .undef  => undef

def div : ℝ' → ℝ' → ℝ'
| .val x, .val y  => if y = 0 then undef else ↑(x / y)
| _, _            => undef

open Classical in
def pow : ℝ' → ℝ' → ℝ'
| .val x, .val y =>
  if 0 < x then ↑(Real.exp (Real.log x * y))
  else if x = 0 ∧ 0 < y then 0
  else if h : x < 0 ∧ ∃ n : ℤ, (n : ℝ) = y then ↑(x ^ (choose h.2 : ℤ))
  else undef
| _, _ => undef

instance : Add ℝ' := ⟨add⟩
instance : Neg ℝ' := ⟨neg⟩
instance : Sub ℝ' := ⟨sub⟩
instance : Mul ℝ' := ⟨mul⟩
instance : Inv ℝ' := ⟨inv⟩
instance : Div ℝ' := ⟨div⟩
instance : Pow ℝ' ℝ' := ⟨pow⟩

decl_info alias add -> Add.add
decl_info alias neg -> Neg.neg
decl_info alias sub -> Sub.sub
decl_info alias mul -> Mul.mul
decl_info alias inv -> Inv.inv
decl_info alias div -> Div.div
decl_info alias pow -> Pow.pow

section
variable (x y : ℝ) (z : ℝ')

theorem add_val_val
  : (x : ℝ') + (y : ℝ') = ↑(x + y)
:= rfl

theorem sub_val_val
  : (x : ℝ') - (y : ℝ') = ↑(x - y)
:= rfl

theorem mul_val_val
  : (x : ℝ') * (y : ℝ') = ↑(x * y)
:= rfl

theorem div_val_val (h_y : y ≠ 0)
  : (x : ℝ') / (y : ℝ') = ↑(x / y)
:= if_neg h_y

theorem add_undef_left
  : undef + z = undef
:= rfl

theorem add_undef_right
  : z + undef = undef
:= by cases z <;> rfl

theorem sub_undef_left
  : undef - z = undef
:= rfl

theorem sub_undef_right
  : z - undef = undef
:= by cases z <;> rfl

theorem mul_undef_left
  : undef * z = undef
:= rfl

theorem mul_undef_right
  : z * undef = undef
:= by cases z <;> rfl

theorem div_val_zero
  : (x : ℝ') / 0 = undef
:= sorry

theorem neg_val
  : - (x : ℝ') = ↑(-x)
:= rfl

theorem inv_val (h_x : x ≠ 0)
  : (x : ℝ')⁻¹ = ↑x⁻¹
:= if_neg h_x

theorem inv_zero : 0⁻¹ = undef := sorry

end

/-! ## Functions -/

noncomputable section

@[reducible] def _root_.Real.sec := fun x ↦ (Real.cos x)⁻¹
@[reducible] def _root_.Real.csc := fun x ↦ (Real.sin x)⁻¹
@[reducible] def _root_.Real.coth := fun x ↦ (Real.tanh x)⁻¹
@[reducible] def _root_.Real.sech := fun x ↦ (Real.cosh x)⁻¹
@[reducible] def _root_.Real.csch := fun x ↦ (Real.sinh x)⁻¹
@[reducible] def _root_.Real.arccot := fun x ↦ Real.pi / 2 - Real.arctan x
@[reducible] def _root_.Real.arcsec := fun x ↦ Real.arccos x⁻¹
@[reducible] def _root_.Real.arccsc := fun x ↦ Real.arcsin x⁻¹

decl_info templates _root_.abs + [{
  label := "common", content := template%:100 ${ r"\left|" arg!(0) r"\right|" }$
}]
decl_info templates Real.sqrt + [{
  label := "common", content := template%:100 ${ r"\sqrt{" arg!(0) r"}" }$
}]
decl_info templates Real.log + [{
  label := "common", content := template%:75 ${ r"\ln" arg(0) }$
}]
decl_info templates Real.logb + [{
  label := "common", content := template%:75 ${ r"\log_{" arg!(0) r"}" arg(1) }$
}]
decl_info templates Real.sin + [{
  label := "common", content := template%:75 ${ r"\sin" arg(0) }$
}]
decl_info templates Real.cos + [{
  label := "common", content := template%:75 ${ r"\cos" arg(0) }$
}]
decl_info templates Real.tan + [{
  label := "common", content := template%:75 ${ r"\tan" arg(0) }$
}]
decl_info templates Real.cot + [{
  label := "common", content := template%:75 ${ r"\cot" arg(0) }$
}]
decl_info templates Real.sec + [{
  label := "common", content := template%:75 ${ r"\sec" arg(0) }$
}]
decl_info templates Real.csc + [{
  label := "common", content := template%:75 ${ r"\csc" arg(0) }$
}]
decl_info templates Real.sinh + [{
  label := "common", content := template%:75 ${ r"\sinh" arg(0) }$
}]
decl_info templates Real.cosh + [{
  label := "common", content := template%:75 ${ r"\cosh" arg(0) }$
}]
decl_info templates Real.tanh + [{
  label := "common", content := template%:75 ${ r"\tanh" arg(0) }$
}]
decl_info templates Real.coth + [{
  label := "common", content := template%:75 ${ r"\coth" arg(0) }$
}]
decl_info templates Real.sech + [{
  label := "common", content := template%:75 ${ r"\operatorname{sech}" arg(0) }$
}]
decl_info templates Real.csch + [{
  label := "common", content := template%:75 ${ r"\operatorname{csch}" arg(0) }$
}]
decl_info templates Real.arcsin + [{
  label := "common", content := template%:75 ${ r"\arcsin" arg(0) }$
}]
decl_info templates Real.arccos + [{
  label := "common", content := template%:75 ${ r"\arccos" arg(0) }$
}]
decl_info templates Real.arctan + [{
  label := "common", content := template%:75 ${ r"\arctan" arg(0) }$
}]
decl_info templates Real.arccot + [{
  label := "common", content := template%:75 ${ r"\operatorname{arccot}" arg(0) }$
}]
decl_info templates Real.arcsec + [{
  label := "common", content := template%:75 ${ r"\operatorname{arcsec}" arg(0) }$
}]
decl_info templates Real.arccsc + [{
  label := "common", content := template%:75 ${ r"\operatorname{arccsc}" arg(0) }$
}]

end

-- TODO: use typeclass
def sqrt : ℝ' → ℝ'
| .val x  => if x ≥ 0 then ↑√x else undef
| _       => undef

def log : ℝ' → ℝ'
| .val x  => if x > 0 then ↑(Real.log x) else undef
| _       => undef

def logb : ℝ' → ℝ' → ℝ'
| .val b, .val x  => if b > 0 ∧ b ≠ 1 ∧ x > 0 then ↑(Real.logb b x) else undef
| _, _            => undef

-- TODO: rewrite this
abbrev sin_ne0 (x : ℝ) : Prop := Real.sin x ≠ 0
abbrev cos_ne0 (x : ℝ) : Prop := Real.cos x ≠ 0

def sin : ℝ' → ℝ'
| .val x  => ↑(Real.sin x)
| .undef  => undef

def cos : ℝ' → ℝ'
| .val x  => ↑(Real.cos x)
| .undef  => undef

def tan : ℝ' → ℝ'
| .val x  => if cos_ne0 x then ↑(Real.tan x) else undef
| .undef  => undef

def cot : ℝ' → ℝ'
| .val x  => if sin_ne0 x then ↑(Real.cot x) else undef
| .undef  => undef

def sec : ℝ' → ℝ'
| .val x  => if cos_ne0 x then ↑(Real.sec x) else undef
| .undef  => undef

def csc : ℝ' → ℝ'
| .val x  => if sin_ne0 x then ↑(Real.csc x) else undef
| .undef  => undef

def sinh : ℝ' → ℝ'
| .val x  => ↑(Real.sinh x)
| .undef  => undef

def cosh : ℝ' → ℝ'
| .val x  => ↑(Real.cosh x)
| .undef  => undef

def tanh : ℝ' → ℝ'
| .val x  => ↑(Real.tanh x)
| .undef  => undef

def coth : ℝ' → ℝ'
| .val x  => if x ≠ 0 then ↑(Real.coth x) else undef
| .undef  => undef

def sech : ℝ' → ℝ'
| .val x  => ↑(Real.sech x)
| .undef  => undef

def csch : ℝ' → ℝ'
| .val x  => if x ≠ 0 then ↑(Real.csch x) else undef
| .undef  => undef

def arcsin : ℝ' → ℝ'
| .val x  => if x ≥ -1 ∧ x ≤ 1 then ↑(Real.arcsin x) else undef
| .undef  => undef

def arccos : ℝ' → ℝ'
| .val x  => if x ≥ -1 ∧ x ≤ 1 then ↑(Real.arccos x) else undef
| .undef  => undef

def arctan : ℝ' → ℝ'
| .val x  => ↑(Real.arctan x)
| .undef  => undef

def arccot : ℝ' → ℝ'
| .val x  => ↑(Real.arccot x)
| .undef  => undef

def arcsec : ℝ' → ℝ'
| .val x  => if x ≤ -1 ∨ x ≥ 1 then ↑(Real.arcsec x) else undef
| .undef  => undef

def arccsc : ℝ' → ℝ'
| .val x  => if x ≤ -1 ∨ x ≥ 1 then ↑(Real.arccsc x) else undef
| .undef  => undef

-- TODO: use typeclass
def abs : ℝ' → ℝ'
| .val x  => ↑|x|
| _       => undef

def floor : ℝ' → ℝ'
| .val x  => ↑(⌊x⌋ : ℝ)
| _       => undef

def ceil : ℝ' → ℝ'
| .val x  => ↑(⌈x⌉ : ℝ)
| _       => undef

decl_info alias sqrt -> Real.sqrt
decl_info alias log -> Real.log
decl_info alias logb -> Real.logb
decl_info alias sin -> Real.sin
decl_info alias cos -> Real.cos
decl_info alias tan -> Real.tan
decl_info alias cot -> Real.cot
decl_info alias sec -> Real.sec
decl_info alias csc -> Real.csc
decl_info alias sinh -> Real.sinh
decl_info alias cosh -> Real.cosh
decl_info alias tanh -> Real.tanh
decl_info alias coth -> Real.coth
decl_info alias sech -> Real.sech
decl_info alias csch -> Real.csch
decl_info alias arcsin -> Real.arcsin
decl_info alias arccos -> Real.arccos
decl_info alias arctan -> Real.arctan
decl_info alias arccot -> Real.arccot
decl_info alias arcsec -> Real.arcsec
decl_info alias arccsc -> Real.arccsc
decl_info alias abs -> _root_.abs
decl_info alias floor -> Int.floor
decl_info alias ceil -> Int.ceil

/-! ## Relations -/

def le : ℝ' → ℝ' → Prop
| .val x, .val y  => x ≤ y
| _, _            => False

def lt : ℝ' → ℝ' → Prop
| .val x, .val y  => x < y
| _, _            => False

instance : LE ℝ' := ⟨le⟩
instance : LT ℝ' := ⟨lt⟩

decl_info alias le -> LE.le
decl_info alias lt -> LT.lt

/-! ## Propositions -/

def isDefined : ℝ' → Prop
| .val _  => True
| .undef  => False

decl_info isDefined {
  templates := [{
    label := "defined", lang := zh, content :=
    template% { arg(0) "有定义" }
  }, {
    label := "defined", lang := en, content :=
    template% { arg(0) "is defined" }
  }]
}

theorem add_isDefined_iff (z w : ℝ')
  : (z + w).isDefined ↔ z.isDefined ∧ w.isDefined
:= by
  change (Real'.add z w).isDefined ↔ z.isDefined ∧ w.isDefined
  cases z <;> cases w <;> simp [Real'.add, Real'.isDefined]

theorem sub_isDefined_iff (z w : ℝ')
  : (z - w).isDefined ↔ z.isDefined ∧ w.isDefined
:= by
  change (Real'.sub z w).isDefined ↔ z.isDefined ∧ w.isDefined
  cases z <;> cases w <;> simp [Real'.sub, Real'.isDefined]

theorem mul_isDefined_iff (z w : ℝ')
  : (z * w).isDefined ↔ z.isDefined ∧ w.isDefined
:= by
  change (Real'.mul z w).isDefined ↔ z.isDefined ∧ w.isDefined
  cases z <;> cases w <;> simp [Real'.mul, Real'.isDefined]

end Real'

end


/-! # The Prelude Page -/

#page title "Prelude"


#page sub title (label := "Constants")
"Constants"

decl_info Real.pi {
  names := [{
    lang := zh, value := "圆周率"
  }, {
    lang := en, value := "Pi"
  }],
  templates := [{
    label := "common", content :=
    template%:100 ${ r"\pi" }$
  }]
}

/-- The constant e, the base of the natural logarithm. -/
@[reducible] noncomputable
def exp1 : ℝ := Real.exp 1

decl_info exp1 {
  names := [{
    lang := zh, value := "自然常数"
  }, {
    lang := en, value := "e"
  }],
  templates := [{
    label := "common", content :=
    template%:100 ${ r"\mathrm e" }$
  }]
}


#page sub title (label := "Concepts")
"Concepts"

/-- The open interval `(a, b)`. -/
@[reducible]
def Ioo (a b : ℝ) : Set ℝ := Set.Ioo a b

decl_info Ioo {
  names := [{lang := zh, value := "开区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
  }]
}

/-- The closed interval `[a, b]`. -/
@[reducible]
def Icc (a b : ℝ) : Set ℝ := Set.Icc a b

decl_info Icc {
  names := [{lang := zh, value := "闭区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left[" arg(0) r"\,,\," arg(1) r"\right]" }$
  }]
}

/-- The half-open interval `(a, b]`. -/
@[reducible]
def Ioc (a b : ℝ) : Set ℝ := Set.Ioc a b

decl_info Ioc {
  names := [{lang := zh, value := "左开右闭区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left(" arg(0) r"\,,\," arg(1) r"\right]" }$
  }]
}

/-- The half-open interval `[a, b)`. -/
@[reducible]
def Ico (a b : ℝ) : Set ℝ := Set.Ico a b

decl_info Ico {
  names := [{lang := zh, value := "左闭右开区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left[" arg(0) r"\,,\," arg(1) r"\right)" }$
  }]
}

/-- The interval `(-∞, b)`. -/
@[reducible]
def Iio (b : ℝ) : Set ℝ := Set.Iio b

decl_info Iio {
  names := [{lang := zh, value := "左无穷右开区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left(-\infty\,,\," arg(0) r"\right)" }$
  }]
}

/-- The interval `(-∞, b]`. -/
@[reducible]
def Iic (b : ℝ) : Set ℝ := Set.Iic b

decl_info Iic {
  names := [{lang := zh, value := "左无穷右闭区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left(-\infty\,,\," arg(0) r"\right]" }$
  }]
}

/-- The interval `(a, +∞)`. -/
@[reducible]
def Ioi (a : ℝ) : Set ℝ := Set.Ioi a

decl_info Ioi {
  names := [{lang := zh, value := "左开右无穷区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left(" arg(0) r"\,,\,+\infty\right)" }$
  }]
}

/-- The interval `[a, +∞)`. -/
@[reducible]
def Ici (a : ℝ) : Set ℝ := Set.Ici a

decl_info Ici {
  names := [{lang := zh, value := "左闭右无穷区间"}],
  templates := [{
    label := "common", content :=
    template% ${ r"\left[" arg(0) r"\,,\,+\infty\right)" }$
  }]
}

/-- The entire real line. -/
@[reducible]
def Iii : Set ℝ := Set.univ

decl_info Iii {
  names := [{lang := zh, value := "实直线"}],
  templates := [{
    label := "bbR", content :=
    template% ${ r"\mathbb R" }$
  }, {
    label := "interval", content :=
    template% ${ r"\left(-\infty\,,\,+\infty\right)" }$
  }]
}


#page sub title (label := "Operators")
"Operators"

/-- The factorial of natural number `n`. -/
@[reducible]
def factorial (n : ℕ) : ℕ := Nat.factorial n

@[inherit_doc] notation:10000 n "!" => factorial n


#page sub title (label := "Facts")
"Facts"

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

script_macro grind "grind" => `(tactic| grind)
script_macro grindParam
"grind" "[" arg:Lean.Parser.Tactic.grindParam "]" => `(tactic| grind [$arg])

open Lean Elab Tactic in
elab (name := specialize_all) "specialize_all" x:term : tactic => withMainContext do
  for h in ← getLCtx do
    unless h.isImplementationDetail do
      evalTactic (← `(tactic|specialize $(mkIdent h.userName) $x)) <|> pure ()

macro "tauto_set" : tactic => `(tactic|
  · simp_all -failIfUnchanged only [
      Set.ext_iff, Set.subset_def,
      Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff,
      Set.symmDiff_def, Set.sdiff_eq, Set.disjoint_iff
    ]
    try intro x
    try specialize_all x
    <;> tauto
)

script_macro tautoSet "tauto_set" => `(tactic| tauto_set)

declare_aesop_rule_sets [AutoContinuity]
declare_aesop_rule_sets [AutoDerivability]

export Finset (range)

/-- The notation typeclass for dependent heterogeneous scalar multiplication.
This enables the notation `a •ᵈ b : γ` where `a : α`, `b : β`. -/
class DHSMul (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a •ᵈ b` computes the product of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hSMul : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent heterogeneous addition.
This enables the notation `a +ᵈ b : γ` where `a : α`, `b : β`. -/
class DHAdd (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a +ᵈ b` computes the sum of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hAdd : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent negation.
This enables the notation `-ᵈa : α` where `a : α`. -/
class DNeg (α : Type u) (γ : outParam (α → Type v)) where
  /-- `-ᵈa` computes the negation of `a`.
  Both meaning and type of this notation is type-dependent. -/
  neg : (α : α) → γ α

/-- The notation typeclass for dependent heterogeneous subtraction.
This enables the notation `a -ᵈ b : γ` where `a : α`, `b : β`. -/
class DHSub (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a -ᵈ b` computes the difference of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hSub : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent heterogeneous multiplication.
This enables the notation `a *ᵈ b : γ` where `a : α`, `b : β`. -/
class DHMul (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a *ᵈ b` computes the product of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hMul : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent inverse.
This enables the notation `¹/a : α` where `a : α`. -/
class DInv (α : Type u) (γ : outParam (α → Type v)) where
  /-- `¹/a` computes the inverse of `a`.
  Both meaning and type of this notation is type-dependent. -/
  inv : (α : α) → γ α

/-- The notation typeclass for dependent heterogeneous division.
This enables the notation `a /ᵈ b : γ` where `a : α`, `b : β`. -/
class DHDiv (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a /ᵈ b` computes the quotient of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hDiv : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent heterogeneous exponentiation.
This enables the notation `a ^ᵈ b : γ` where `a : α`, `b : β`. -/
class DHPow (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a ^ᵈ b` computes `a` to the power of `b`.
  Both meaning and type of this notation is type-dependent. -/
  hPow : (a : α) → (b : β) → γ a b

/-- The notation typeclass for dependent heterogeneous composition.
This enables the notation `a ∘ᵈ b : γ` where `a : α`, `b : β`. -/
class DHComp (α : Type u) (β : Type v) (γ : outParam (α → β → Type w)) where
  /-- `a ∘ᵈ b` computes the composition of `a` and `b`.
  Both meaning and type of this notation is type-dependent. -/
  hComp : (a : α) → (b : β) → γ a b

@[inherit_doc] infixr:73 " •ᵈ " => DHSMul.hSMul
@[inherit_doc] infixl:65 " +ᵈ " => DHAdd.hAdd
@[inherit_doc] prefix:75 "-ᵈ"   => DNeg.neg
@[inherit_doc] infixl:65 " -ᵈ " => DHSub.hSub
@[inherit_doc] infixl:70 " *ᵈ " => DHMul.hMul
@[inherit_doc] prefix:max "¹/"  => DInv.inv
@[inherit_doc] infixl:70 " /ᵈ " => DHDiv.hDiv
@[inherit_doc] infixr:80 " ^ᵈ " => DHPow.hPow
@[inherit_doc] infixr:90 " ∘ᵈ " => DHComp.hComp
