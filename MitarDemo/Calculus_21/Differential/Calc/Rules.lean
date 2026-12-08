/-
    «Calculus_21».Differential.Calc.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Differential.Calc.Expr
import «Calculus_21».Derivative.Elementary

noncomputable section

namespace DifferentialValue
variable {a : ℝ} {A B : DifferentialValue a} {p q : ℝ}

theorem eval_add (hA : A.eval = some p) (hB : B.eval = some q) :
    (A + B).eval = some (p + q) := by simp [eval, hA, hB]

theorem eval_neg (hA : A.eval = some p) :
    (-A).eval = some (-p) := by simp [eval, hA]

theorem eval_smul (c : ℝ) (hA : A.eval = some p) :
    (c * A).eval = some (c * p) := by simp [eval, hA]

theorem result_add (hA : A =. p * (.dx : DifferentialValue a))
    (hB : B =. q * (.dx : DifferentialValue a)) :
    A + B =. (p + q) * (.dx : DifferentialValue a) :=
  result_iff.mpr (eval_add (result_iff.mp hA) (result_iff.mp hB))

theorem result_neg (hA : A =. p * (.dx : DifferentialValue a)) :
    -A =. (-p) * (.dx : DifferentialValue a) :=
  result_iff.mpr (eval_neg (result_iff.mp hA))

theorem result_sub (hA : A =. p * (.dx : DifferentialValue a))
    (hB : B =. q * (.dx : DifferentialValue a)) :
    A - B =. (p - q) * (.dx : DifferentialValue a) := by
  apply result_iff.mpr
  change (A + -B).eval = some (p - q)
  simpa [sub_eq_add_neg] using eval_add (result_iff.mp hA) (eval_neg (result_iff.mp hB))

theorem result_smul (c : ℝ) (hA : A =. p * (.dx : DifferentialValue a)) :
    c * A =. (c * p) * (.dx : DifferentialValue a) :=
  result_iff.mpr (eval_smul c (result_iff.mp hA))

@[gcongr]
theorem add_congr (hA : A =. B) {C E : DifferentialValue a} (hC : C =. E) :
    A + C =. B + E := by
  rw [polyEq_iff_sem_subset] at hA hC ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some b =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using hA : A.Sem ⊆ {b})
    cases hd : E.eval with
    | none => simp [Sem, eval, hb, hd]
    | some d =>
      have hc := sem_some_iff.mp (by simpa [Sem, hd] using hC : C.Sem ⊆ {d})
      simp [Sem, eval, ha, hb, hc, hd]

@[gcongr]
theorem neg_congr (h : A =. B) : -A =. -B := by
  rw [polyEq_iff_sem_subset] at h ⊢
  cases hb : B.eval with
  | none => simp [Sem, eval, hb]
  | some b =>
    have ha := sem_some_iff.mp (by simpa [Sem, hb] using h : A.Sem ⊆ {b})
    simp [Sem, eval, ha, hb]

@[gcongr]
theorem sub_congr (hA : A =. B) {C E : DifferentialValue a} (hC : C =. E) :
    A - C =. B - E := add_congr hA (neg_congr hC)

end DifferentialValue

namespace DifferentialExpr
variable {a p q c : ℝ} {f g : ℝ → ℝ}

private theorem equiv_of_result {A B : DifferentialValue a} {v : ℝ}
    (hA : A =. v * (.dx : DifferentialValue a))
    (hB : B =. v * (.dx : DifferentialValue a)) : A ≃ᵈ B :=
  (DifferentialValue.result_iff.mp hA).trans
    (DifferentialValue.result_iff.mp hB).symm

theorem add (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f + g) a =. (p + q) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.add (iff_deriv.mp hf) (iff_deriv.mp hg)).total

theorem add_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f + g) a ≃ᵈ
      DifferentialExpr f a + DifferentialExpr g a :=
  equiv_of_result (add hf hg) (DifferentialValue.result_add hf hg)

theorem neg (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (-f) a =. (-p) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.neg (iff_deriv.mp hf)).total

theorem neg_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (-f) a ≃ᵈ -DifferentialExpr f a :=
  equiv_of_result (neg hf) (DifferentialValue.result_neg hf)

theorem sub (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f - g) a =. (p - q) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.sub (iff_deriv.mp hf) (iff_deriv.mp hg)).total

theorem sub_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f - g) a ≃ᵈ
      DifferentialExpr f a - DifferentialExpr g a :=
  equiv_of_result (sub hf hg) (DifferentialValue.result_sub hf hg)

theorem smul (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (c • f) a =. (c * p) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.smul (k := c) (iff_deriv.mp hf)).total

theorem smul_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (c • f) a ≃ᵈ c * DifferentialExpr f a :=
  equiv_of_result (smul hf) (DifferentialValue.result_smul c hf)

theorem mul (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f * g) a =.
      (p * g a + q * f a) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  convert (Deriv.mul (iff_deriv.mp hf) (iff_deriv.mp hg)).total using 1
  · rfl
  · simp only [total]
    ring

theorem mul_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f * g) a ≃ᵈ
      g a * DifferentialExpr f a + f a * DifferentialExpr g a := by
  apply equiv_of_result (mul hf hg)
  convert DifferentialValue.result_add
    (DifferentialValue.result_smul (g a) hf)
    (DifferentialValue.result_smul (f a) hg) using 1
  ring

theorem npow (n : ℕ) (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (f ^ n) a =.
      ((n : ℝ) * p * f a ^ (n - 1)) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.npow (n := n) (iff_deriv.mp hf)).total

theorem npow_equiv (n : ℕ)
    (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a)) :
    DifferentialExpr (f ^ n) a ≃ᵈ
      ((n : ℝ) * f a ^ (n - 1)) * DifferentialExpr f a := by
  apply equiv_of_result (npow n hf)
  convert DifferentialValue.result_smul ((n : ℝ) * f a ^ (n - 1)) hf using 1
  ring

theorem inv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hnz : f a ≠ 0) :
    DifferentialExpr f⁻¹ a =.
      (-p / f a ^ 2) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.inv (iff_deriv.mp hf) hnz).total

theorem inv_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hnz : f a ≠ 0) :
    DifferentialExpr f⁻¹ a ≃ᵈ
      (-(1 / f a ^ 2)) * DifferentialExpr f a := by
  apply equiv_of_result (inv hf hnz)
  convert DifferentialValue.result_smul (-(1 / f a ^ 2)) hf using 1
  ring

theorem div (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a))
    (hnz : g a ≠ 0) :
    DifferentialExpr (f / g) a =.
      ((p * g a - q * f a) / (g a ^ 2)) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  convert (Deriv.div hnz (iff_deriv.mp hf) (iff_deriv.mp hg)).total using 1
  · rfl
  · simp only [total]
    ring

theorem div_equiv (hf : DifferentialExpr f a =. p * (.dx : DifferentialValue a))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a))
    (hnz : g a ≠ 0) :
    DifferentialExpr (f / g) a ≃ᵈ
      (1 / g a ^ 2) *
        (g a * DifferentialExpr f a - f a * DifferentialExpr g a) := by
  apply equiv_of_result (div hf hg hnz)
  apply DifferentialValue.result_iff.mpr
  have hsub := DifferentialValue.result_sub
    (DifferentialValue.result_smul (g a) hf)
    (DifferentialValue.result_smul (f a) hg)
  have hs := DifferentialValue.eval_smul (1 / g a ^ 2)
    (DifferentialValue.result_iff.mp hsub)
  convert hs using 1
  ring

theorem comp (hf : DifferentialExpr f (g a) =. p * (.dx : DifferentialValue (g a)))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f ∘ g) a =. (p * q) * (.dx : DifferentialValue a) := by
  apply iff_deriv.mpr
  exact (Deriv.comp (iff_deriv.mp hf) (iff_deriv.mp hg) (by trivial)).total

theorem comp_equiv (hf : DifferentialExpr f (g a) =. p * (.dx : DifferentialValue (g a)))
    (hg : DifferentialExpr g a =. q * (.dx : DifferentialValue a)) :
    DifferentialExpr (f ∘ g) a ≃ᵈ p * DifferentialExpr g a :=
  equiv_of_result (comp hf hg) (DifferentialValue.result_smul p hg)

end DifferentialExpr

/-- Reduce a derivative goal to a differential calculation, preserving the
domain side-condition for a partial `RFunction`. -/
macro "use_diff" : tactic => `(tactic|
  first
  | apply DifferentialExpr.iff_deriv.mp
  | apply (DifferentialExpr.iff_deriv_on ?_).mp
)

/-- Reduce a known differential result to a real coefficient. -/
macro "diff_simp" : tactic => `(tactic|
  first
  | apply DifferentialValue.result_iff.mpr
    simp [DifferentialValue.eval]
  | simp [DifferentialValue.Equiv, DifferentialValue.eval]
)
