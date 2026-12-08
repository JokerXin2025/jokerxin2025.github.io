/-
    «Calculus_21».Function.Tactics.CountableZeros.Total
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.Tactics.CountableZeros.Rules
import Calculus_21.Function.CountableZeros.Total

/-! # Automation for countable zeros of total real maps

These rules keep total-map reciprocals and quotients separate from `RFunction`
operations, whose domains exclude denominator zeros.
-/

-- Normalize pointwise notation without unfolding the domain-relative predicate.
attribute [aesop norm unfold (rule_sets := [AutoCountableZeros])]
  _root_.const Function.const

attribute [aesop norm simp (rule_sets := [AutoCountableZeros])]
  Function.comp_def Pi.add_def Pi.sub_def Pi.mul_def Pi.div_def Pi.neg_def Pi.inv_def
  Pi.pow_def

-- Matching at reducible transparency keeps different transcendental functions
-- distinct, avoiding expensive attempts to unfold their real implementations.
attribute [aesop safe apply (transparency := reducible) (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.total_id
  RFunction.CountableZeros.total_add_const
  RFunction.CountableZeros.total_sub_const
  RFunction.CountableZeros.total_natPow_zero
  RFunction.CountableZeros.total_intPow_zero
  RFunction.CountableZeros.total_exp
  RFunction.CountableZeros.total_cosh
  RFunction.CountableZeros.total_sech
  RFunction.CountableZeros.total_arccot
  RFunction.CountableZeros.total_sin_basic
  RFunction.CountableZeros.total_cos_basic
  RFunction.CountableZeros.total_tan_basic
  RFunction.CountableZeros.total_cot_basic
  RFunction.CountableZeros.total_sec_basic
  RFunction.CountableZeros.total_csc_basic
  RFunction.CountableZeros.total_ln_basic
  RFunction.CountableZeros.total_abs_basic
  RFunction.CountableZeros.total_natPow_basic
  RFunction.CountableZeros.total_intPow_basic
  RFunction.CountableZeros.total_npow
  RFunction.CountableZeros.total_exp_basic
  RFunction.CountableZeros.total_cosh_basic
  RFunction.CountableZeros.total_sinh_basic
  RFunction.CountableZeros.total_tanh_basic
  RFunction.CountableZeros.total_sech_basic
  RFunction.CountableZeros.total_csch_basic
  RFunction.CountableZeros.total_coth_basic
  RFunction.CountableZeros.total_arcsin_basic
  RFunction.CountableZeros.total_arctan_basic
  RFunction.CountableZeros.total_arccot_basic
  RFunction.CountableZeros.total_arccsc_basic

-- Applying a structural sufficient condition must permit backtracking to other
-- available conditions, including hypotheses about the complete expression.
attribute [aesop unsafe 90% apply (transparency := reducible) (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.total_constant
  RFunction.CountableZeros.total_neg
  RFunction.CountableZeros.total_inv
  RFunction.CountableZeros.total_mul
  RFunction.CountableZeros.total_div
  RFunction.CountableZeros.total_smul
  RFunction.CountableZeros.total_abs
  RFunction.CountableZeros.total_natPow
  RFunction.CountableZeros.total_intPow
  RFunction.CountableZeros.total_comp_npow
  RFunction.CountableZeros.total_sinh
  RFunction.CountableZeros.total_tanh
  RFunction.CountableZeros.total_csch
  RFunction.CountableZeros.total_coth
  RFunction.CountableZeros.total_sin
  RFunction.CountableZeros.total_cos
  RFunction.CountableZeros.total_tan
  RFunction.CountableZeros.total_cot
  RFunction.CountableZeros.total_sec
  RFunction.CountableZeros.total_csc
  RFunction.CountableZeros.total_ln
  RFunction.CountableZeros.total_log_basic
  RFunction.CountableZeros.total_log
  RFunction.CountableZeros.total_sqrt
  RFunction.CountableZeros.total_rpow
  RFunction.CountableZeros.total_expow
  RFunction.CountableZeros.total_arcsin
  RFunction.CountableZeros.total_arctan
  RFunction.CountableZeros.total_arccsc
  RFunction.CountableZeros.total_arccos
  RFunction.CountableZeros.total_arcsec

attribute [aesop unsafe 50% apply (transparency := reducible) (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.total_of_ne
  RFunction.CountableZeros.total_of_injective

namespace AutoCountableZeros

-- Composition normalization exposes the applications of these notation aliases.
private theorem total_compNpow {f : ℝ → ℝ} {n : ℤ}
    (h : (total f).CountableZeros) :
    (total (fun x ↦ npow n (f x))).CountableZeros :=
  RFunction.CountableZeros.total_comp_npow h n

private theorem total_compPow {f : ℝ → ℝ} {a : ℝ} (h : ∀ x, 0 < f x) :
    (total (fun x ↦ _root_.pow a (f x))).CountableZeros :=
  RFunction.CountableZeros.total_rpow h

attribute [aesop unsafe 90% apply (transparency := reducible) (rule_sets := [AutoCountableZeros])]
  total_compNpow total_compPow

end AutoCountableZeros
