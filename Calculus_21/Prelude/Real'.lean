/-
    «Calculus_21».Prelude.Real'
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Init


/-! # Real Number Expression `ℝ'` -/

namespace Calculus_21

noncomputable section

/-- A real number expression (possibly undefined). -/
inductive Real' where
| val (_ : ℝ)
| undef
deriving DecidableEq

notation "ℝ'"     => Real'
notation "undef"  => Real'.undef

end

decl_info wrapper Real'.val 0
decl_info Real'.undef {
  names := [ zh => "无定义" ; en => "undefined" ]
}

instance : Coe ℝ ℝ' := ⟨Real'.val⟩
instance (n : ℕ) : OfNat ℝ' n := ⟨Real'.val n⟩

/-- The `↑'` notation represents the coercion `ℝ → ℝ'`. -/
notation:max "↑'" x:max => ((x : ℝ) : ℝ')

/-- The `↑ₙ'` notation represents the coercion `ℕ → ℝ → ℝ'`. -/
notation:max "↑ₙ'" n:max => (((n : ℕ) : ℝ) : ℝ')


namespace Real'

instance : Add ℝ' where add
| .val x, .val y  => ↑(x + y)
| _, _            => undef

instance : Neg ℝ' where neg
| .val x  => ↑(-x)
| .undef  => undef

instance : Sub ℝ' := ⟨(· + -·)⟩

instance : Mul ℝ' where mul
| .val x, .val y  => ↑(x * y)
| _, _            => undef

noncomputable instance : Inv ℝ' where inv
| .val x  => if x = 0 then undef else ↑x⁻¹
| .undef  => undef

noncomputable instance : Div ℝ' := ⟨(· * ·⁻¹)⟩

open Classical in
noncomputable instance : Pow ℝ' ℝ' where pow
| .val x, .val y =>
  if 0 < x then ↑(Real.exp (Real.log x * y))
  else if x = 0 ∧ 0 < y then 0
  else if h : x < 0 ∧ ∃ n : ℤ, (n : ℝ) = y then ↑(x ^ (choose h.2 : ℤ))
  else undef
| _, _ => undef

/-! ### Finite-value arithmetic

These lemmas are the bridge from the partial arithmetic on `Real'` to the
ordinary arithmetic on `ℝ`.  In particular, the lemmas involving division
must carry the relevant nonzero hypothesis: division by zero is `undef` in
`Real'`, rather than zero.
-/

theorem val_zero : (0 : ℝ') = Real'.val (0 : ℝ) := by
  simp [OfNat.ofNat]

theorem val_one : (1 : ℝ') = Real'.val (1 : ℝ) := by
  simp [OfNat.ofNat]

@[simp] theorem val_zero_eq_zero : Real'.val (0 : ℝ) = (0 : ℝ') := by
  simp [OfNat.ofNat]

@[simp] theorem val_one_eq_one : Real'.val (1 : ℝ) = (1 : ℝ') := by
  simp [OfNat.ofNat]

@[simp] theorem add_val_val (x y : ℝ)
    : (x : ℝ') + (y : ℝ') = Real'.val (x + y)
  := rfl

@[simp] theorem neg_val_val (x : ℝ)
    : -(x : ℝ') = Real'.val (-x)
  := rfl

@[simp] theorem sub_val_val (x y : ℝ)
    : (x : ℝ') - (y : ℝ') = Real'.val (x - y)
  := rfl

@[simp] theorem mul_val_val (x y : ℝ)
    : (x : ℝ') * (y : ℝ') = Real'.val (x * y)
  := rfl

theorem inv_val_val {x : ℝ} (h : x ≠ 0)
    : (x : ℝ')⁻¹ = Real'.val x⁻¹
  := if_neg h

theorem div_val_val {x y : ℝ} (h : y ≠ 0)
    : (x : ℝ') / (y : ℝ') = Real'.val (x / y)
  := by
    change (Real'.val x * (if y = 0 then undef else Real'.val y⁻¹)) = _
    rw [if_neg h]
    rfl

theorem zero_div_val {y : ℝ} (h : y ≠ 0)
    : (0 : ℝ') / (y : ℝ') = (0 : ℝ')
  := by
    rw [val_zero, div_val_val h]
    exact congrArg Real'.val (zero_div y)

theorem val_zero_div_val {y : ℝ} (h : y ≠ 0)
    : Real'.val (0 : ℝ) / (y : ℝ') = Real'.val (0 : ℝ)
  := by
    rw [val_zero_eq_zero]
    exact zero_div_val h

theorem div_self_val {x : ℝ} (h : x ≠ 0)
    : (x : ℝ') / (x : ℝ') = (1 : ℝ')
  := by
    rw [div_val_val h, val_one]
    exact congrArg Real'.val (div_self h)

theorem sub_val_ne_zero {x y : ℝ} (h : x ≠ y)
    : (x : ℝ') - (y : ℝ') ≠ (0 : ℝ') := by
  rw [sub_val_val]
  intro hz
  have hz' : x - y = 0 := by
    have hz'' : Real'.val (x - y) = Real'.val (0 : ℝ) :=
      hz.trans val_zero_eq_zero.symm
    exact Real'.val.inj hz''
  exact h (sub_eq_zero.mp hz')

macro "real'_simp" : tactic => `(tactic|
  first
  | exact Real'.zero_div_val (by assumption)
  | exact Real'.div_self_val (by assumption)
  | simp only [Real'.val_zero_eq_zero, Real'.val_one_eq_one,
      Real'.add_val_val, Real'.neg_val_val, Real'.sub_val_val,
      Real'.mul_val_val]
)

/-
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
:= sorry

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
-/

noncomputable section

@[reducible] def _root_.Real.sec := fun x ↦ (Real.cos x)⁻¹
@[reducible] def _root_.Real.csc := fun x ↦ (Real.sin x)⁻¹
@[reducible] def _root_.Real.coth := fun x ↦ (Real.tanh x)⁻¹
@[reducible] def _root_.Real.sech := fun x ↦ (Real.cosh x)⁻¹
@[reducible] def _root_.Real.csch := fun x ↦ (Real.sinh x)⁻¹
@[reducible] def _root_.Real.arccot := fun x ↦ Real.pi / 2 - Real.arctan x
@[reducible] def _root_.Real.arcsec := fun x ↦ Real.arccos x⁻¹
@[reducible] def _root_.Real.arccsc := fun x ↦ Real.arcsin x⁻¹

decl_info templates _root_.abs + [
  "common" => template%:100 ${ r"\left|" arg!(0) r"\right|" }$
]
decl_info templates Real.sqrt + [
  "common" => template%:100 ${ r"\sqrt{" arg!(0) r"}" }$
]
decl_info templates Real.log + [
  "common" => template%:75 ${ r"\ln" arg(0) }$
]
decl_info templates Real.logb + [
  "common" => template%:75 ${ r"\log_{" arg!(0) r"}" arg(1) }$
]
decl_info templates Real.sin + [
  "common" => template%:75 ${ r"\sin" arg(0) }$
]
decl_info templates Real.cos + [
  "common" => template%:75 ${ r"\cos" arg(0) }$
]
decl_info templates Real.tan + [
  "common" => template%:75 ${ r"\tan" arg(0) }$
]
decl_info templates Real.cot + [
  "common" => template%:75 ${ r"\cot" arg(0) }$
]
decl_info templates Real.sec + [
  "common" => template%:75 ${ r"\sec" arg(0) }$
]
decl_info templates Real.csc + [
  "common" => template%:75 ${ r"\csc" arg(0) }$
]
decl_info templates Real.sinh + [
  "common" => template%:75 ${ r"\sinh" arg(0) }$
]
decl_info templates Real.cosh + [
  "common" => template%:75 ${ r"\cosh" arg(0) }$
]
decl_info templates Real.tanh + [
  "common" => template%:75 ${ r"\tanh" arg(0) }$
]
decl_info templates Real.coth + [
  "common" => template%:75 ${ r"\coth" arg(0) }$
]
decl_info templates Real.sech + [
  "common" => template%:75 ${ r"\operatorname{sech}" arg(0) }$
]
decl_info templates Real.csch + [
  "common" => template%:75 ${ r"\operatorname{csch}" arg(0) }$
]
decl_info templates Real.arcsin + [
  "common" => template%:75 ${ r"\arcsin" arg(0) }$
]
decl_info templates Real.arccos + [
  "common" => template%:75 ${ r"\arccos" arg(0) }$
]
decl_info templates Real.arctan + [
  "common" => template%:75 ${ r"\arctan" arg(0) }$
]
decl_info templates Real.arccot + [
  "common" => template%:75 ${ r"\operatorname{arccot}" arg(0) }$
]
decl_info templates Real.arcsec + [
  "common" => template%:75 ${ r"\operatorname{arcsec}" arg(0) }$
]
decl_info templates Real.arccsc + [
  "common" => template%:75 ${ r"\operatorname{arccsc}" arg(0) }$
]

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

end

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

def isDefined : ℝ' → Prop
| .val _  => True
| .undef  => False

decl_info isDefined {
  templates := [
    "defined" | zh => template% { arg(0) "有定义" }
    "defined" | en => template% { arg(0) "is defined" }
  ]
}

theorem add_isDefined_iff (z w : ℝ')
  : (z + w).isDefined ↔ z.isDefined ∧ w.isDefined
:= sorry

theorem sub_isDefined_iff (z w : ℝ')
  : (z - w).isDefined ↔ z.isDefined ∧ w.isDefined
:= sorry

theorem mul_isDefined_iff (z w : ℝ')
  : (z * w).isDefined ↔ z.isDefined ∧ w.isDefined
:= sorry

end Real'

end Calculus_21
