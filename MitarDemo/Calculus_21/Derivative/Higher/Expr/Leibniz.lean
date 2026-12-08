/-
    «Calculus_21».Derivative.Higher.Expr.Leibniz
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Higher.MathlibBridge
import «Calculus_21».Derivative.Higher.Expr.Elementary


/-! # Leibniz Rule for Higher Derivatives -/

namespace NthDeriv
variable {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}

theorem leibniz_of_contDiff
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    NthDeriv n (_root_.total (f * g)) x
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n - k) g x) := by
  have hfg : ContDiff ℝ ⊤ (f * g) := hf.mul hg
  have h := of_contDiff hfg n x
  rw [iteratedDeriv_mul
    (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp))] at h
  exact h

end NthDeriv

namespace NthDerivExprRule
variable {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}

theorem leibniz_of_contDiff
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    D[n] (f * g) x =
      .exists (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k f x * iteratedDeriv (n - k) g x) :=
  NthDerivValue.eval_exists_iff.mpr (NthDeriv.leibniz_of_contDiff hf hg)

end NthDerivExprRule
