/-
    «Calculus_21».Derivative.Higher.Expr.Elementary
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.Expr.Rules
import «Calculus_21».Derivative.Elementary
import «Calculus_21».Derivative.Higher.MathlibBridge


/-! # Elementary Higher Derivative Expressions -/

namespace NthDerivExprRule
variable {n : ℕ} {c a b x : ℝ}

private theorem diff_constant (c : ℝ) : Diff (Const c) = Const 0 := by
  classical
  apply RFunction.ext
  · funext y
    have hy : (Const c).isDerivableAt y := ⟨0, Deriv.Constant y⟩
    change (if h : (Const c).isDerivableAt y then Classical.choose h else 0) = 0
    rw [dif_pos hy]
    exact FuncLimit.unique (Classical.choose_spec hy) (Deriv.Constant y)
  · ext y
    change (Const c).isDerivableAt y ↔ True
    simp only [iff_true]
    exact ⟨0, Deriv.Constant y⟩

private theorem nthDiff_constant (n : ℕ) (c : ℝ) :
    NthDiff (n + 1) (Const c) = Const 0 := by
  induction n with
  | zero => exact diff_constant c
  | succ n ih =>
    rw [NthDiff_succ, ih, diff_constant]

private theorem constant_nth (n : ℕ) (c x : ℝ) :
    NthDeriv (n + 1) (Const c) x 0 := by
  induction n with
  | zero => exact ⟨⟨c, ⟨rfl, trivial⟩⟩, Deriv.Constant x⟩
  | succ n ih =>
    exact ⟨⟨0, ih⟩, by rw [nthDiff_constant]; exact Deriv.Constant x⟩

theorem constant_zero : D[0] (fun _ : ℝ => c) x = .exists c :=
  NthDerivValue.eval_zero

theorem constant_succ : D[n + 1] (fun _ : ℝ => c) x = .exists 0 := by
  exact NthDerivValue.eval_exists_iff.mpr (constant_nth n c x)

theorem identity_zero : D[0] (fun t : ℝ => t) x = .exists x :=
  NthDerivValue.eval_zero

theorem identity_one : D[1] (fun t : ℝ => t) x = .exists 1 := by
  apply NthDerivValue.eval_exists_iff.mpr
  exact ⟨⟨x, ⟨rfl, trivial⟩⟩, Deriv.Identity x⟩

theorem identity_succ_succ : D[n + 2] (fun t : ℝ => t) x = .exists 0 := by
  apply NthDerivValue.eval_exists_iff.mpr
  have hdiff : Diff Ident = Const 1 := by
    classical
    apply RFunction.ext
    · funext y
      have hy : Ident.isDerivableAt y := ⟨1, Deriv.Identity y⟩
      change (if h : Ident.isDerivableAt y then Classical.choose h else 0) = 1
      rw [dif_pos hy]
      exact FuncLimit.unique (Classical.choose_spec hy) (Deriv.Identity y)
    · ext y
      change Ident.isDerivableAt y ↔ True
      simp only [iff_true]
      exact ⟨1, Deriv.Identity y⟩
  have hbase : NthDeriv 1 Ident x 1 :=
    ⟨⟨x, ⟨rfl, trivial⟩⟩, Deriv.Identity x⟩
  have hstep : ∀ m, NthDeriv (m + 2) Ident x 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨1, hbase⟩, ?_⟩
      rw [show NthDiff 1 Ident = Const 1 from hdiff]
      exact Deriv.Constant x
    | succ m ih =>
      refine ⟨⟨0, ih⟩, ?_⟩
      have heq : NthDiff (m + 2) Ident = Const 0 := by
        rw [show NthDiff (m + 2) Ident = NthDiff (m + 1) (Diff Ident) by
          rw [nthDiff_diff]]
        rw [hdiff, nthDiff_constant]
      rw [heq]
      exact Deriv.Constant x
  exact hstep n

theorem affine_zero : D[0] (fun t : ℝ => a * t + b) x = .exists (a * x + b) :=
  NthDerivValue.eval_zero

theorem affine_one : D[1] (fun t : ℝ => a * t + b) x = .exists a := by
  apply NthDerivValue.eval_exists_iff.mpr
  refine ⟨⟨a * x + b, ⟨rfl, trivial⟩⟩, ?_⟩
  constructor
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t ht
    exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩,
      sub_ne_zero.mpr ht.2.2⟩
  · intro ε hε
    refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    have htx : t - x ≠ 0 := sub_ne_zero.mpr ht.2.2
    change ((a * t + b) - (a * x + b)) / (t - x) ∈ Nbho a ε
    have heq : ((a * t + b) - (a * x + b)) / (t - x) = a := by
      field_simp
      ring
    rw [heq]
    exact ⟨by linarith, by linarith⟩

private theorem diff_affine (a b : ℝ) :
    Diff (total (fun t : ℝ => a * t + b)) = Const a := by
  classical
  have hderiv : ∀ y, Deriv (total (fun t : ℝ => a * t + b)) y a := by
    intro y
    exact (NthDerivValue.eval_exists_iff.mp
      (affine_one (a := a) (b := b) (x := y))).deriv
  apply RFunction.ext
  · funext y
    have hy : (total (fun t : ℝ => a * t + b)).isDerivableAt y := ⟨a, hderiv y⟩
    change (if h : (total (fun t : ℝ => a * t + b)).isDerivableAt y then
      Classical.choose h else 0) = a
    rw [dif_pos hy]
    exact FuncLimit.unique (Classical.choose_spec hy) (hderiv y)
  · ext y
    change (total (fun t : ℝ => a * t + b)).isDerivableAt y ↔ True
    simp only [iff_true]
    exact ⟨a, hderiv y⟩

theorem affine_succ_succ :
    D[n + 2] (fun t : ℝ => a * t + b) x = .exists 0 := by
  apply NthDerivValue.eval_exists_iff.mpr
  let F := total (fun t : ℝ => a * t + b)
  have hbase : NthDeriv 1 F x a := NthDerivValue.eval_exists_iff.mp affine_one
  have hstep : ∀ m, NthDeriv (m + 2) F x 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨⟨a, hbase⟩, ?_⟩
      rw [show NthDiff 1 F = Const a from diff_affine a b]
      exact Deriv.Constant x
    | succ m ih =>
      refine ⟨⟨0, ih⟩, ?_⟩
      have heq : NthDiff (m + 2) F = Const 0 := by
        rw [show NthDiff (m + 2) F = NthDiff (m + 1) (Diff F) by
          rw [nthDiff_diff]]
        rw [diff_affine, nthDiff_constant]
      rw [heq]
      exact Deriv.Constant x
  exact hstep n

/-- A total function with a globally known derivative agrees with its `Diff`. -/
private theorem diff_total_of_deriv {f g : ℝ → ℝ}
    (h : ∀ x, Deriv (total f) x (g x)) :
    Diff (total f) = total g := by
  classical
  apply RFunction.ext
  · funext x
    have hx : (total f).isDerivableAt x := ⟨g x, h x⟩
    change (if h : (total f).isDerivableAt x then Classical.choose h else 0) = g x
    rw [dif_pos hx]
    exact FuncLimit.unique (Classical.choose_spec hx) (h x)
  · ext x
    change (total f).isDerivableAt x ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨g x, h x⟩⟩

/-- A sequence of globally defined derivative functions determines all orders. -/
private theorem nthDiff_total_of_deriv (f : ℕ → ℝ → ℝ)
    (h : ∀ n x, Deriv (total (f n)) x (f (n + 1) x)) :
    ∀ n, NthDiff n (total (f 0)) = total (f n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [NthDiff_succ, ih]
    exact diff_total_of_deriv (h n)

private theorem nthDeriv_total_of_deriv (f : ℕ → ℝ → ℝ)
    (h : ∀ n x, Deriv (total (f n)) x (f (n + 1) x))
    (n : ℕ) (x : ℝ) :
    NthDeriv n (total (f 0)) x (f n x) := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    refine ⟨⟨f n x, ih⟩, ?_⟩
    rw [nthDiff_total_of_deriv f h n]
    exact h n x

theorem exponential (x : ℝ) (n : ℕ) : D[n] exp x = .exists (exp x) := by
  have hd : ∀ (m : ℕ) (y : ℝ),
      Deriv (total (fun t : ℝ => exp t)) y (exp y) := by
    intro _ y
    exact (Deriv.Exp y).total
  have h := nthDeriv_total_of_deriv (fun _ => _root_.Real.exp) hd n x
  exact NthDerivValue.eval_exists_iff.mpr h

/-- The four-periodic sequence of derivatives of sine. -/
noncomputable def trigDerivative : ℕ → ℝ → ℝ
| 0 => sin
| 1 => cos
| 2 => -sin
| 3 => -cos
| n + 4 => trigDerivative n

private theorem trigDerivative_succ (n : ℕ) (x : ℝ) :
    Deriv (total (trigDerivative n)) x (trigDerivative (n + 1) x) := by
  have hperiod (m : ℕ) : trigDerivative (m + 4) = trigDerivative m := by
    funext y
    rfl
  have hcycle (r : ℕ) (hr : r < 4) (y : ℝ) :
      Deriv (total (trigDerivative r)) y (trigDerivative (r + 1) y) := by
    interval_cases r
    · exact (Deriv.Sin y).total
    · exact (Deriv.Cos y).total
    · have h : Deriv (-Sin) y (-(cos y)) :=
        (Deriv.Sin y).neg
      change Deriv (total (-sin)) y (-cos y)
      exact h.total
    · have h : Deriv (-Cos) y (sin y) := by
        convert (Deriv.Cos y).neg using 1
        simp
      change Deriv (total (-cos)) y (sin y)
      exact h.total
  have hm := hcycle (n % 4) (Nat.mod_lt _ (by omega)) x
  have hrepr : n % 4 + 4 * (n / 4) = n := by omega
  have hrepr' : n % 4 + 1 + 4 * (n / 4) = n + 1 := by omega
  have hreduce : ∀ (r k : ℕ), trigDerivative (r + 4 * k) = trigDerivative r := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, ← add_assoc, hperiod, ih]
  have hn : trigDerivative n = trigDerivative (n % 4) := by
    calc
      trigDerivative n = trigDerivative (n % 4 + 4 * (n / 4)) := by rw [hrepr]
      _ = trigDerivative (n % 4) := hreduce _ _
  have hs : trigDerivative (n + 1) = trigDerivative (n % 4 + 1) := by
    calc
      trigDerivative (n + 1) = trigDerivative (n % 4 + 1 + 4 * (n / 4)) := by rw [hrepr']
      _ = trigDerivative (n % 4 + 1) := hreduce _ _
  rw [hn, hs]
  exact hm

theorem sine (n : ℕ) (x : ℝ) :
    D[n] sin x = .exists (trigDerivative n x) := by
  have h := nthDeriv_total_of_deriv trigDerivative trigDerivative_succ n x
  exact NthDerivValue.eval_exists_iff.mpr h

theorem cosine (n : ℕ) (x : ℝ) :
    D[n] cos x = .exists (trigDerivative (n + 1) x) := by
  have h : NthDeriv n (total (trigDerivative 1)) x
      (trigDerivative (n + 1) x) := by
    have hd : ∀ m y, Deriv (total (trigDerivative (m + 1))) y
        (trigDerivative (m + 1 + 1) y) := by
      intro m y
      exact trigDerivative_succ (m + 1) y
    simpa only [Nat.zero_add, Nat.add_assoc] using
      nthDeriv_total_of_deriv (fun m => trigDerivative (m + 1)) hd n x
  exact NthDerivValue.eval_exists_iff.mpr h

private theorem deriv_total_pow (m : ℕ) (x : ℝ) :
    Deriv (total (fun t : ℝ => t ^ m)) x
      ((m : ℝ) * x ^ (m - 1)) := by
  have h : Deriv (Ident ^ m) x
      ((m : ℝ) * 1 * x ^ (m - 1)) := (Deriv.Identity x).npow
  have heq : Ident ^ m = total (fun t : ℝ => t ^ m) := by
    apply RFunction.ext
    · rfl
    · ext y
      change (y ∈ Iii ↔ y ∈ Iii)
      rfl
  rw [heq] at h
  simpa only [mul_one] using h

private theorem deriv_total_pow_coeff (c : ℝ) (m : ℕ) (x : ℝ) :
    Deriv (total (fun t : ℝ => c * t ^ m)) x
      (c * (m : ℝ) * x ^ (m - 1)) := by
  have h := (deriv_total_pow m x).smul (k := c)
  have heq : c • total (fun t : ℝ => t ^ m) =
      total (fun t : ℝ => c * t ^ m) := by
    apply RFunction.ext <;> rfl
  rw [heq] at h
  simpa only [mul_assoc] using h

private theorem deriv_total_pow_falling (m k : ℕ) (x : ℝ) :
    Deriv (total (fun t : ℝ => (m.descFactorial k : ℝ) * t ^ (m - k))) x
      ((m.descFactorial (k + 1) : ℝ) * x ^ (m - (k + 1))) := by
  by_cases hk : k < m
  · have hs : m - k = (m - (k + 1)) + 1 := by omega
    have hc : (m.descFactorial (k + 1) : ℝ) =
        (m.descFactorial k : ℝ) * (m - k : ℕ) := by
      rw [Nat.descFactorial_succ]
      exact_mod_cast (Nat.mul_comm (m - k) (m.descFactorial k))
    convert deriv_total_pow_coeff (m.descFactorial k : ℝ) (m - k) x using 1
    rw [hc, show m - (k + 1) = m - k - 1 by omega]
  · have hz' : m.descFactorial (k + 1) = 0 := by
      exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have heq : (fun t : ℝ => (m.descFactorial k : ℝ) * t ^ (m - k)) =
        fun _ => (m.descFactorial k : ℝ) := by
      funext t
      simp [show m - k = 0 by omega]
    rw [heq, hz', Nat.cast_zero, zero_mul]
    change Deriv (total (const (m.descFactorial k : ℝ))) x 0
    exact (Deriv.Constant (C := (m.descFactorial k : ℝ)) x).total

theorem natural_power (m n : ℕ) (x : ℝ) :
    D[n] (fun t : ℝ => t ^ m) x =
      .exists ((m.descFactorial n : ℝ) * x ^ (m - n)) := by
  let f : ℕ → ℝ → ℝ :=
    fun k t => (m.descFactorial k : ℝ) * t ^ (m - k)
  have hd : ∀ k y, Deriv (total (f k)) y (f (k + 1) y) := by
    intro k y
    exact deriv_total_pow_falling m k y
  have h := nthDeriv_total_of_deriv f hd n x
  have hzero : f 0 = (fun t : ℝ => t ^ m) := by
    funext t
    simp [f]
  rw [hzero] at h
  exact NthDerivValue.eval_exists_iff.mpr h

theorem natural_power_above (m n : ℕ) (x : ℝ) (h : m < n) :
    D[n] (fun t : ℝ => t ^ m) x = .exists 0 := by
  rw [natural_power]
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem natural_power_le (m n : ℕ) (x : ℝ) (_h : n ≤ m) :
    D[n] (fun t : ℝ => t ^ m) x =
      .exists ((m.descFactorial n : ℝ) * x ^ (m - n)) :=
  natural_power m n x

theorem finite_polynomial (s : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    D[n] (fun t : ℝ => ∑ k ∈ s, c k * t ^ k) x =
      .exists (∑ k ∈ s, c k * (k.descFactorial n : ℝ) * x ^ (k - n)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases n with
    | zero => exact constant_zero
    | succ n => exact constant_succ
  | @insert k s hk ih =>
    have hterm : D[n] (fun t : ℝ => c k * t ^ k) x =
        .exists (c k * (k.descFactorial n : ℝ) * x ^ (k - n)) := by
      have hp := natural_power k n x
      by_cases hc : c k = 0
      · simp only [hc, zero_mul]
        cases n with
        | zero => exact constant_zero
        | succ n => exact constant_succ
      · apply NthDerivValue.polyEq_exists_iff.mp
        calc
          _ = D[n] (c k • fun t : ℝ => t ^ k) x := rfl
          _ =. c k • D[n] (fun t : ℝ => t ^ k) x := NthDerivExprRule.smul
          _ = .exists (c k * (k.descFactorial n : ℝ) * x ^ (k - n)) := by
            rw [hp, NthDerivValue.smul_exists]
            congr 1
            ring
    have hsum := NthDerivExprRule.add_of_exists
      (PolyCalc.pe_of_eq hterm) (PolyCalc.pe_of_eq ih)
    apply NthDerivValue.polyEq_exists_iff.mp
    convert hsum using 1
    · congr 1
      funext t
      simp [Finset.sum_insert hk]
    · simp [Finset.sum_insert hk]

theorem finite_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (d : ι → ℝ) (n : ℕ) (x : ℝ)
    (h : ∀ i ∈ s, D[n] (f i) x = .exists (d i)) :
    D[n] (fun t => ∑ i ∈ s, f i t) x = .exists (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    cases n with
    | zero => exact constant_zero
    | succ n => exact constant_succ
  | @insert i s hi ih =>
    have hsum := NthDerivExprRule.add_of_exists
      (PolyCalc.pe_of_eq (h i (Finset.mem_insert_self _ _)))
      (PolyCalc.pe_of_eq (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))
    apply NthDerivValue.polyEq_exists_iff.mp
    convert hsum using 1
    · congr 1
      funext t
      simp [Finset.sum_insert hi]
    · simp [Finset.sum_insert hi]

theorem affine_comp_of_contDiff {f : ℝ → ℝ}
    (h : ContDiff ℝ ⊤ f) (n : ℕ) (a b x : ℝ) :
    D[n] (fun t : ℝ => f (a * t + b)) x =
      .exists (a ^ n * iteratedDeriv n f (a * x + b)) := by
  have hc : ContDiff ℝ ⊤ (fun t : ℝ => f (a * t + b)) := by fun_prop
  have hi := NthDeriv.of_contDiff hc n x
  have heq : iteratedDeriv n (fun t : ℝ => f (a * t + b)) x =
      a ^ n * iteratedDeriv n f (a * x + b) := by
    have hshiftSmooth : ContDiff ℝ (n : ℕ∞) (fun u : ℝ => f (u + b)) := by
      exact h.of_le (by simp) |>.comp (by fun_prop)
    have hmul := iteratedDeriv_comp_const_mul
      (f := fun u : ℝ => f (u + b)) (n := n) hshiftSmooth a
    have hshift := iteratedDeriv_comp_add_const n f b
    have hpoint := congrFun hmul x
    rw [hshift] at hpoint
    exact hpoint
  rw [← heq]
  exact NthDerivValue.eval_exists_iff.mpr hi

theorem polynomial (p : Polynomial ℝ) (n : ℕ) (x : ℝ) :
    D[n] (fun t : ℝ => p.eval t) x =
      .exists (∑ k ∈ p.support,
        p.coeff k * (k.descFactorial n : ℝ) * x ^ (k - n)) := by
  have hp (t : ℝ) : p.eval t = ∑ k ∈ p.support, p.coeff k * t ^ k := by
    exact Polynomial.eval_eq_sum
  rw [show (fun t : ℝ => p.eval t) =
    (fun t : ℝ => ∑ k ∈ p.support, p.coeff k * t ^ k) from funext hp]
  exact finite_polynomial p.support p.coeff n x

end NthDerivExprRule
