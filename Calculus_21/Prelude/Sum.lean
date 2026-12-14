/-
    «Calculus_21».Prelude.Sum
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Mathlib.Data.Int.Interval
import «Calculus_21».Prelude.RSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Int.SuccPred


/-! # Finite Sums of Real Functions over Integer Intervals -/

namespace Calculus_21

open Lean.Parser.Tactic in
macro "push_neg" cfg:optConfig loc:(location)? : tactic =>
  `(tactic| push $cfg:optConfig Not $[$loc]?)

namespace Real'

instance : Zero ℝ' := ⟨(0 : ℝ')⟩

@[simp]
theorem zero_def : (Zero.zero : ℝ') = (0 : ℝ') := rfl

@[simp]
theorem add_undef_left (z : ℝ') : undef + z = undef := rfl

@[simp]
theorem add_undef_right (z : ℝ') : z + undef = undef := by
  cases z <;> rfl

@[simp]
theorem neg_undef : (-undef : ℝ') = undef := rfl

@[simp]
theorem sub_undef_left (z : ℝ') : undef - z = undef := rfl

@[simp]
theorem sub_undef_right (z : ℝ') : z - undef = undef := by
  cases z <;> rfl

@[simp]
theorem mul_undef_left (z : ℝ') : undef * z = undef := rfl

@[simp]
theorem mul_undef_right (z : ℝ') : z * undef = undef := by
  cases z <;> rfl

@[simp]
theorem abs_undef : Real'.abs undef = undef := rfl

@[simp]
theorem abs_val (x : ℝ) : Real'.abs (x : ℝ') = Real'.val |x| := rfl

@[simp]
theorem cast_int_add_one (k : ℤ) : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by
  norm_num

@[simp]
theorem cast_int_sub_one (k : ℤ) : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by
  norm_num

protected theorem zero_add (z : ℝ') : 0 + z = z := by
  cases z with
  | val x =>
    change Real'.val (((0 : ℕ) : ℝ) + x) = Real'.val x
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
    exact congrArg Real'.val (zero_add x)
  | «undef» => rfl

protected theorem add_zero (z : ℝ') : z + 0 = z := by
  cases z with
  | val x =>
    change Real'.val (x + ((0 : ℕ) : ℝ)) = Real'.val x
    rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
    exact congrArg Real'.val (add_zero x)
  | «undef» => rfl

protected theorem add_assoc (x y z : ℝ') : (x + y) + z = x + (y + z) := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg Real'.val (_root_.add_assoc _ _ _)

protected theorem add_comm (x y : ℝ') : x + y = y + x := by
  cases x <;> cases y <;>
    first | rfl | exact congrArg Real'.val (_root_.add_comm _ _)

instance : AddCommMonoid ℝ' where
  add := (· + ·)
  add_assoc := Real'.add_assoc
  zero := 0
  zero_add := Real'.zero_add
  add_zero := Real'.add_zero
  nsmul := nsmulRec
  add_comm := Real'.add_comm

@[simp]
theorem neg_zero : -(0 : ℝ') = (0 : ℝ') := by
  change -(Real'.val ((0 : ℕ) : ℝ)) = Real'.val ((0 : ℕ) : ℝ)
  rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  exact congrArg Real'.val (_root_.neg_zero : -(0 : ℝ) = 0)

theorem neg_add (x y : ℝ') : -(x + y) = -x + -y := by
  cases x <;> cases y <;>
    first | rfl | exact congrArg Real'.val (_root_.neg_add _ _)

theorem sub_eq_add_neg (x y : ℝ') : x - y = x + -y := rfl

theorem val_mul_zero (c : ℝ) : (c : ℝ') * 0 = 0 := by
  change Real'.val (c * ((0 : ℕ) : ℝ)) = Real'.val ((0 : ℕ) : ℝ)
  rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  exact congrArg Real'.val (mul_zero c)

theorem zero_mul_val (c : ℝ) : 0 * (c : ℝ') = 0 := by
  change Real'.val (((0 : ℕ) : ℝ) * c) = Real'.val ((0 : ℕ) : ℝ)
  rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  exact congrArg Real'.val (zero_mul c)

theorem val_mul_add (c : ℝ) (x y : ℝ')
    : (c : ℝ') * (x + y) = (c : ℝ') * x + (c : ℝ') * y := by
  cases x <;> cases y <;>
    first | rfl | exact congrArg Real'.val (mul_add _ _ _)

theorem add_mul_val (c : ℝ) (x y : ℝ')
    : (x + y) * (c : ℝ') = x * (c : ℝ') + y * (c : ℝ') := by
  cases x <;> cases y <;>
    first | rfl | exact congrArg Real'.val (add_mul _ _ _)

/-- Coercion `ℝ → ℝ'` as an additive monoid homomorphism. -/
def valAddMonoidHom : ℝ →+ ℝ' where
  toFun := Real'.val
  map_zero' := val_zero_eq_zero
  map_add' _ _ := rfl

/-- Negation on `ℝ'` as an additive monoid homomorphism. -/
def negAddMonoidHom : ℝ' →+ ℝ' where
  toFun := (- ·)
  map_zero' := neg_zero
  map_add' := neg_add

/-- Left multiplication by a finite real number as an additive monoid homomorphism on `ℝ'`. -/
def mulLeftAddMonoidHom (c : ℝ) : ℝ' →+ ℝ' where
  toFun := ((c : ℝ') * ·)
  map_zero' := val_mul_zero c
  map_add' := val_mul_add c

/-- Right multiplication by a finite real number as an additive monoid homomorphism on `ℝ'`. -/
def mulRightAddMonoidHom (c : ℝ) : ℝ' →+ ℝ' where
  toFun := (· * (c : ℝ'))
  map_zero' := zero_mul_val c
  map_add' := add_mul_val c

/-- Extract the underlying real value from `ℝ'`, defaulting to `0` on `undef`. -/
def toReal : ℝ' → ℝ
| .val x => x
| .undef => 0

@[simp]
theorem toReal_val (x : ℝ) : (x : ℝ').toReal = x := rfl

@[simp]
theorem toReal_undef : (undef : ℝ').toReal = 0 := rfl

@[simp]
theorem toReal_zero : (0 : ℝ').toReal = 0 := by
  change Real'.toReal (Real'.val ((0 : ℕ) : ℝ)) = (0 : ℝ)
  rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  rfl

@[simp]
theorem val_isDefined (x : ℝ) : (x : ℝ').isDefined := trivial

@[simp]
theorem zero_isDefined : (0 : ℝ').isDefined := by
  change (Real'.val ((0 : ℕ) : ℝ)).isDefined
  rw [show ((0 : ℕ) : ℝ) = 0 by norm_num]
  trivial

@[simp]
theorem not_undef_isDefined : ¬ (undef : ℝ').isDefined := not_false

theorem isDefined_iff_exists_val {z : ℝ'}
    : z.isDefined ↔ ∃ x : ℝ, z = x := by
  cases z with
  | val x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩
  | «undef» =>
    refine ⟨fun h => False.elim h, ?_⟩
    rintro ⟨x, hx⟩
    cases hx

theorem val_toReal {z : ℝ'} (h : z.isDefined) : (z.toReal : ℝ') = z := by
  rcases isDefined_iff_exists_val.mp h with ⟨x, rfl⟩
  rfl

theorem eq_undef_iff_not_isDefined {z : ℝ'}
    : z = undef ↔ ¬ z.isDefined := by
  cases z <;> simp [isDefined]

theorem add_isDefined {z w : ℝ'}
    : (z + w).isDefined ↔ z.isDefined ∧ w.isDefined := by
  cases z <;> cases w <;> simp [isDefined]

theorem neg_isDefined {z : ℝ'}
    : (-z).isDefined ↔ z.isDefined := by
  cases z <;> simp [isDefined]

theorem sub_isDefined {z w : ℝ'}
    : (z - w).isDefined ↔ z.isDefined ∧ w.isDefined := by
  cases z <;> cases w <;> simp [isDefined]

theorem mul_isDefined {z w : ℝ'}
    : (z * w).isDefined ↔ z.isDefined ∧ w.isDefined := by
  cases z <;> cases w <;> simp [isDefined]

@[simp]
theorem val_le_val (x y : ℝ) : (x : ℝ') ≤ (y : ℝ') ↔ x ≤ y := Iff.rfl

@[simp]
theorem val_lt_val (x y : ℝ) : (x : ℝ') < (y : ℝ') ↔ x < y := Iff.rfl

theorem le_iff_toReal {x y : ℝ'}
    : x ≤ y ↔ x.isDefined ∧ y.isDefined ∧ x.toReal ≤ y.toReal := by
  cases x <;> cases y <;> simp [LE.le, le, isDefined, toReal]

theorem lt_iff_toReal {x y : ℝ'}
    : x < y ↔ x.isDefined ∧ y.isDefined ∧ x.toReal < y.toReal := by
  cases x <;> cases y <;> simp [LT.lt, lt, isDefined, toReal]

theorem isDefined_of_le {x y : ℝ'} (h : x ≤ y) : x.isDefined ∧ y.isDefined :=
  ⟨(le_iff_toReal.mp h).1, (le_iff_toReal.mp h).2.1⟩

theorem isDefined_of_lt {x y : ℝ'} (h : x < y) : x.isDefined ∧ y.isDefined :=
  ⟨(lt_iff_toReal.mp h).1, (lt_iff_toReal.mp h).2.1⟩

theorem le_of_lt {x y : ℝ'} (h : x < y) : x ≤ y := by
  rcases lt_iff_toReal.mp h with ⟨hx, hy, hlt⟩
  exact le_iff_toReal.mpr ⟨hx, hy, _root_.le_of_lt hlt⟩

theorem le_refl_of_isDefined {x : ℝ'} (hx : x.isDefined) : x ≤ x :=
  le_iff_toReal.mpr ⟨hx, hx, _root_.le_refl _⟩

theorem le_trans {x y z : ℝ'} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases le_iff_toReal.mp hxy with ⟨hx, _, hxy'⟩
  rcases le_iff_toReal.mp hyz with ⟨_, hz, hyz'⟩
  exact le_iff_toReal.mpr ⟨hx, hz, _root_.le_trans hxy' hyz'⟩

theorem val_sum {α : Type*} (s : Finset α) (g : α → ℝ)
    : ((∑ k ∈ s, g k : ℝ) : ℝ') = ∑ k ∈ s, (g k : ℝ') :=
  map_sum valAddMonoidHom g s

open Classical in
theorem sum_isDefined_iff_finset {α : Type*} {s : Finset α} {g : α → ℝ'}
    : (∑ k ∈ s, g k).isDefined ↔ ∀ k ∈ s, (g k).isDefined := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_isDefined, ih, Finset.forall_mem_insert]

theorem sum_eq_val_sum_toReal {α : Type*} {s : Finset α} {g : α → ℝ'}
    (h : ∀ k ∈ s, (g k).isDefined)
    : ∑ k ∈ s, g k = ((∑ k ∈ s, (g k).toReal : ℝ) : ℝ') := by
  rw [val_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (val_toReal (h k hk)).symm

end Real'

noncomputable section

def FiniteSum (f : RSequence) (a b : ℕ) : ℝ' :=
  match b with
  | 0 => if a = 0 then f 0 else 0
  | b + 1 => FiniteSum f a b + if a ≤ b + 1 then f (b + 1) else 0

decl_info FiniteSum {
  names := [ zh => "有限求和" ; en => "finite sum" ],
  templates := [
    "common" =>
      template% ${ r"\sum\limits_{" binder(2,1) r"=" arg(0) r"}^{" arg!(1) r"}" body(2,1) }$
    "sum" | zh =>
      template% { arg(2) "从" arg(0) "到" arg(1) "的和" }
    "sum" | en =>
      template% { "the sum of" arg(2) "from" arg(0) "to" arg(1) }
  ]
}

notation:max "Σ" "[" a "," b "]" f:arg => FiniteSum f a b

namespace FiniteSum
variable {a b c d : ℕ} {f g : RSequence}

#page theorem congr
    (h_eq : ∀ k : ℕ, a ≤ k → k ≤ b → f k = g k)
  : Σ[a,b] λk.f = Σ[a,b] λk.g
:= sorry

@[simp]
#page theorem of_null
    (h_ab : a > b)
  : Σ[a,b] λk.f = 0
:= sorry

@[simp]
#page theorem of_singleton
  : Σ[a,a] λk.f = f a
:= sorry

#page theorem of_pair
  : Σ[a,a+1] λk.f = f a + f (a + 1)
:= sorry

#page theorem succ_left
    (h_ab : a ≤ b)
  : Σ[a,b] λk.f = f a + Σ[a+1,b] λk.f
:= sorry

#page theorem succ_right
    (h_ab : a ≤ b + 1)
  : Σ[a,b+1] λk.f = Σ[a,b] λk.f + f (b + 1)
:= sorry

#page theorem split
    (h_ab : a ≤ b + 1) (h_bc : b ≤ c)
  : Σ[a,c] λk.f = Σ[a,b] λk.f + Σ[b+1,c] λk.f
:= sorry

/-- The sum is defined iff `f` is defined at all integer points of `[a, b]`. -/
theorem isDefined_iff
  : (Σ[a,b] f).isDefined ↔ ∀ k ∈ Finset.Icc a b, (f k).isDefined := sorry

/-
/-- The sum is defined iff all integer points of `[a, b]` lie in `f.domain`. -/
theorem isDefined_iff_mem_domain
  : (Σ[a,b] f).isDefined ↔ ∀ k ∈ Finset.Icc a b, (k : ℝ) ∈ f.domain := by
  rw [isDefined_iff]
  rfl
-/

/-- The sum is undefined iff `f` is undefined at some integer point of `[a, b]`. -/
theorem eq_undef_iff
  : Σ[a,b] f = undef ↔ ∃ k ∈ Finset.Icc a b, f k = undef := by
  rw [Real'.eq_undef_iff_not_isDefined, isDefined_iff]
  push_neg
  constructor
  · rintro ⟨k, hk, hk'⟩
    exact ⟨k, hk, Real'.eq_undef_iff_not_isDefined.mpr hk'⟩
  · rintro ⟨k, hk, hk'⟩
    exact ⟨k, hk, Real'.eq_undef_iff_not_isDefined.mp hk'⟩

/-- The sum of the zero function is zero. -/
@[simp]
theorem zero : Σ[a,b] (fun _ ↦ 0) = 0 := sorry

/-
/-- The sum of the constant function `Const c` over `[a, b]`. -/
theorem const (h : a ≤ b + 1) (c : ℝ)
  : Σ[a,b] (fun _ ↦ c) = ((((b + 1 - a : ℤ) : ℝ) : ℝ')) * c := by
  rw [eq_vals (f := (fun _ ↦ c)) (by
    intro k hk
    exact Real'.val_isDefined c)]
  refine congrArg Real'.val ?_
  simp only [Real'.toReal_val]
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have hnn : (((b + 1 - a).toNat : ℕ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ b + 1 - a)
  rw [hnn]
-/

#page theorem smul (C : ℝ)
  : Σ[a,b] (fun x ↦ ↑'C * f x) = ↑'C * Σ[a,b] λk.f
:= sorry

#page theorem smul' (C : ℝ)
  : Σ[a,b] (fun x ↦ f x * ↑'C) = ↑'C * Σ[a,b] λk.f
:= sorry

#page theorem add
  : Σ[a,b] (fun x ↦ f x + g x) = Σ[a,b] λk.f + Σ[a,b] λk.g
:= sorry

#page theorem neg
  : Σ[a,b] (fun x ↦ - f x) = - Σ[a,b] λk.f
:= sorry

#page theorem sub
  : Σ[a,b] (fun x ↦ f x - g x) = Σ[a,b] λk.f - Σ[a,b] λk.g
:= sorry

#page theorem div_const {C : ℝ}
    (h_C : C ≠ 0)
  : Σ[a,b] (fun x ↦ f x / ↑'C) = Σ[a,b] λk.f / ↑'C
:= sorry

#page theorem mono
    (h_le : ∀ k : ℕ, a ≤ k → k ≤ b → f k ≤ g k)
  : Σ[a,b] λk.f ≤ Σ[a,b] λk.g
:= sorry

#page theorem smono
    (h_ab : a ≤ b)
    (h_lt : ∀ k : ℕ, a ≤ k → k ≤ b → f k < g k)
  : Σ[a,b] λk.f < Σ[a,b] λk.g
:= sorry

#page theorem nonneg
    (h_ge : ∀ k : ℕ, a ≤ k → k ≤ b → f k ≥ 0)
  : Σ[a,b] λk.f ≥ 0
:= sorry

#page theorem pos
    (h_ab : a ≤ b)
    (h_gt : ∀ k : ℕ, a ≤ k → k ≤ b → f k > 0)
  : Σ[a,b] λk.f > 0
:= sorry

#page theorem nonpos
    (h_le : ∀ k : ℕ, a ≤ k → k ≤ b → f k ≤ 0)
  : Σ[a,b] λk.f ≤ 0
:= sorry

#page theorem abs_ineq
    (h_isD : ∀ k : ℕ, a ≤ k → k ≤ b → (f k).isDefined)
  : Real'.abs (Σ[a,b] λk.f) ≤ Σ[a,b] (fun x ↦ Real'.abs (f x))
:= sorry

/-
theorem shift_index
  : Σ[a,b] λk.f = Σ[a+d,b+d] (fun x ↦ f (x - d))
:= by
  unfold sum
  exact Finset.sum_nbij' (s := Finset.Icc a b) (t := Finset.Icc (a + d) (b + d))
    (fun k => k + d) (fun k => k - d)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by
      exact congrArg f (by norm_num))

theorem shift_index'
  : Σ[a,b] λk.f = Σ[a-d,b-d] (fun x ↦ f (x + d))
:= by
  unfold sum
  exact Finset.sum_nbij' (s := Finset.Icc a b) (t := Finset.Icc (a - d) (b - d))
    (fun k => k - d) (fun k => k + d)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by
      exact congrArg f (by norm_num))

theorem neg_index
  : Σ[a,b] (fun x ↦ f (-x)) = Σ[-b,-a] λk.f
:= by
  unfold sum
  exact Finset.sum_nbij' (s := Finset.Icc a b) (t := Finset.Icc (-b) (-a))
    (fun k => -k) (fun k => -k)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by
      exact congrArg f (by norm_num))

theorem reflect
  : Σ[a,b] λk.f = Σ[a,b] (fun x ↦ f (a + b - x))
:= by
  unfold sum
  exact Finset.sum_nbij' (s := Finset.Icc a b) (t := Finset.Icc a b)
    (fun k => a + b - k) (fun k => a + b - k)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun k hk => by omega) (fun k hk => by omega)
    (fun k hk => by
      exact congrArg f (by norm_num))
-/

/-! ### Telescoping sums -/

private theorem telescoping_toReal {a b : ℤ} (f : ℤ → ℝ) (hab : a ≤ b + 1) :
    (∑ k ∈ Finset.Icc a b, (f (k + 1) - f k)) = f (b + 1) - f a := by
  by_cases hba : b < a
  · have hba' : b + 1 = a := by omega
    rw [Finset.Icc_eq_empty_of_lt hba, Finset.sum_empty]
    rw [hba']
    ring
  · have hsub : ((b - a).toNat : ℤ) = b - a := by omega
    have hP : ∀ m : ℕ,
        (∑ k ∈ Finset.Icc a (a + m), (f (k + 1) - f k)) = f (a + m + 1) - f a := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        rw [show Finset.Icc a a = {a} by ext; simp]
        rw [Finset.sum_singleton]
      | succ m ih =>
        rw [show a + ↑(m + 1) = a + ↑m + 1 by omega]
        rw [← Finset.insert_Icc_right_eq_Icc_add_one (a := a) (b := a + m) (by omega)]
        rw [Finset.sum_insert]
        · rw [ih]
          ring_nf
        · intro hk
          rw [Finset.mem_Icc] at hk
          omega
    have hthis := hP (b - a).toNat
    rw [hsub] at hthis
    have hab' : a + (b - a) = b := by omega
    rw [hab'] at hthis
    exact hthis

/-
/-- Telescoping sum of the forward differences of `f`. -/
theorem telescoping (hab : a ≤ b + 1) (h : ∀ k ∈ Finset.Icc a (b + 1), (f k).isDefined)
  : Σ[a,b] (fun x ↦ f (x + 1) - f x) = f (b + 1) - f a := by
  rw [eq_vals (f := (fun x ↦ f (x + 1) - f x)) (by
    intro k hk
    rw [Real'.sub_isDefined]
    constructor
    · have hk' := Finset.mem_Icc.mp hk
      have h1 := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa [Real'.cast_int_add_one] using h1
    · have hk' := Finset.mem_Icc.mp hk
      exact h k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))]
  change Real'.val (∑ k ∈ Finset.Icc a b, ((fun x ↦ f (x + 1) - f x) k).toReal : ℝ)
      = f (b + 1) - f a
  have hb1 := h (b + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ha := h a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hb1' : (f (((b : ℤ) : ℝ) + 1)).isDefined := by
    simpa [Real'.cast_int_add_one] using hb1
  rw [← Real'.val_toReal hb1', ← Real'.val_toReal ha]
  rw [Real'.sub_val_val]
  congr 1
  calc
    (∑ k ∈ Finset.Icc a b, ((fun x ↦ f (x + 1) - f x) k).toReal : ℝ)
        = ∑ k ∈ Finset.Icc a b, ((f ((k + 1 : ℤ) : ℝ)).toReal - (f k).toReal) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          have h1 := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have h2 := h k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          change (f (↑k + 1) - f ↑k).toReal = (f ↑(k + 1)).toReal - (f ↑k).toReal
          rw [← Real'.cast_int_add_one]
          rw [← Real'.val_toReal h1, ← Real'.val_toReal h2]
          rw [Real'.sub_val_val]
          simp
    _   = (f (b + 1)).toReal - (f a).toReal := by
          rw [← Real'.cast_int_add_one]
          exact telescoping_toReal (fun k => (f k).toReal) hab

/-- Telescoping sum of the backward differences of `f`. -/
theorem telescoping' (hab : a ≤ b + 1) (h : ∀ k ∈ Finset.Icc a (b + 1), (f k).isDefined)
  : Σ[a,b] (fun x ↦ f x - f (x + 1)) = f a - f (b + 1) := by
  rw [eq_vals (f := (fun x ↦ f x - f (x + 1))) (by
    intro k hk
    rw [Real'.sub_isDefined]
    constructor
    · have hk' := Finset.mem_Icc.mp hk
      exact h k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · have hk' := Finset.mem_Icc.mp hk
      have h1 := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simpa [Real'.cast_int_add_one] using h1)]
  change Real'.val (∑ k ∈ Finset.Icc a b, ((fun x ↦ f x - f (x + 1)) k).toReal : ℝ)
      = f a - f (b + 1)
  have hb1 := h (b + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ha := h a (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hb1' : (f (((b : ℤ) : ℝ) + 1)).isDefined := by
    simpa [Real'.cast_int_add_one] using hb1
  rw [← Real'.val_toReal ha, ← Real'.val_toReal hb1']
  rw [Real'.sub_val_val]
  congr 1
  calc
    (∑ k ∈ Finset.Icc a b, ((fun x ↦ f x - f (x + 1)) k).toReal : ℝ)
        = ∑ k ∈ Finset.Icc a b, ((f k).toReal - (f ((k + 1 : ℤ) : ℝ)).toReal) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          have h1 := h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have h2 := h k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          change (f ↑k - f (↑k + 1)).toReal = (f ↑k).toReal - (f ↑(k + 1)).toReal
          rw [← Real'.cast_int_add_one]
          rw [← Real'.val_toReal h2, ← Real'.val_toReal h1]
          rw [Real'.sub_val_val]
          simp
    _   = (f a).toReal - (f (b + 1)).toReal := by
          calc
            (∑ k ∈ Finset.Icc a b, ((f k).toReal - (f ((k + 1 : ℤ) : ℝ)).toReal) : ℝ)
                = ∑ k ∈ Finset.Icc a b, -((f ((k + 1 : ℤ) : ℝ)).toReal - (f k).toReal) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  ring
            _   = -∑ k ∈ Finset.Icc a b, ((f ((k + 1 : ℤ) : ℝ)).toReal - (f k).toReal) := by
                  rw [Finset.sum_neg_distrib]
            _   = -((f ((b + 1 : ℤ) : ℝ)).toReal - (f (a : ℝ)).toReal) := by
                  exact congrArg Neg.neg (telescoping_toReal (fun k => (f k).toReal) hab)
            _   = (f (a : ℝ)).toReal - (f (b + 1)).toReal := by
                  rw [← Real'.cast_int_add_one]
                  ring
-/

end FiniteSum

end

end Calculus_21
