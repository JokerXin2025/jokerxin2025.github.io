/-
    «Calculus_21».Limit.Expr.ProperReflect
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Algebra


namespace LimitValue.isProper
variable {P : Prop} {cond : Prop} {A B : LimitValue}

private lemma getEq
  : A.isProper → ∃ a : ℝ, A = the a
:= by intro h; cases A <;> cases h; exact ⟨_, rfl⟩

private lemma getPe
  : A.isProper → ∃ a : ℝ, A =. the a
:= by intro h; obtain ⟨a, ha⟩ := getEq h; exact ⟨a, PolyCalc.pe_of_eq ha⟩

private lemma add_left
  : (A + B).isProper → A.isProper
:= by intro h; cases A <;> cases B <;> trivial

private lemma add_right
  : (A + B).isProper → B.isProper
:= by intro h; rw [add_comm] at h; exact add_left h

private lemma neg
  : (-A).isProper → A.isProper
:= by intro h; cases A <;> trivial

private lemma mul_left
  : (A * B).isProper → A.isProper
:= by
  intro h
  cases A <;> cases B
  all_goals first
  | trivial
  | dsimp only [HMul.hMul, Mul.mul] at h; split_ifs at h <;> trivial

private lemma mul_right
  : (A * B).isProper → B.isProper
:= by intro h; rw [mul_comm] at h; exact mul_left h

private lemma inv_finite {a : ℝ}
  : (the a : LimitValue)⁻¹.isProper → a ≠ 0
:= by
  intro h h_b
  rw [h_b] at h
  change (if 0 ≠ 0 then the 0⁻¹ else ∞).isProper at h
  rw_neg not_ne_iff.mpr rfl at h
  trivial

private instance
  : AutoProperReflect A (∃ a : ℝ, A = the a) True
:= ⟨fun _ => getEq⟩

private instance
  : AutoProperReflect A (∃ a : ℝ, A =. the a) True
:= ⟨fun _ => getPe⟩

private instance
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (A + B) P cond
:= ⟨(h.reflect · ·.add_left)⟩

private instance
    [h : AutoProperReflect B P cond]
  : AutoProperReflect (A + B) P cond
:= ⟨(h.reflect · ·.add_right)⟩

private instance
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (-A) P cond
:= ⟨(h.reflect · ·.neg)⟩

private instance
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (A - B) P cond
:= ⟨(h.reflect · ·.add_left)⟩

private instance
    [h : AutoProperReflect B P cond]
  : AutoProperReflect (A - B) P cond
:= ⟨(h.reflect · ·.add_right.neg)⟩

private instance
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (A * B) P cond
:= ⟨(h.reflect · ·.mul_left)⟩

private instance
    [h : AutoProperReflect B P cond]
  : AutoProperReflect (A * B) P cond
:= ⟨(h.reflect · ·.mul_right)⟩

private instance {a : ℝ}
  : AutoProperReflect (the a : LimitValue)⁻¹ (a ≠ 0) True
:= ⟨fun _ => inv_finite⟩

private instance {n : ℕ} {a : ℝ}
  : AutoProperReflect (the (a ^ n) : LimitValue)⁻¹ (a ≠ 0) (n ≠ 0)
:= by
  constructor
  intro h_cond h_proper h_b
  apply inv_finite h_proper
  simp only [h_b, ne_eq, h_cond, not_false_eq_true, zero_pow]

private instance {a : ℝ}
    [h : AutoProperReflect A P cond]
  : AutoProperReflect (A / the a) P cond
:= ⟨(h.reflect · ·.mul_left)⟩

private instance {a : ℝ}
    [h : AutoProperReflect (the a : LimitValue)⁻¹ P cond]
  : AutoProperReflect (A / the a) P cond
:= ⟨(h.reflect · ·.mul_right)⟩

end LimitValue.isProper
