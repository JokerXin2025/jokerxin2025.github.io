/-
    «Calculus_21».Function.Tactics.CountableZeros.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Function.CountableZeros
import Calculus_21.Function.Tactics.CountableZeros.Init

/-! # Domain-relative rules for `countable_zeros`

Conditional sufficient rules remain unsafe so a failed structural proof can
fall back to a countable domain, injectivity, or the relevant fibers.
Normalization deliberately preserves the `RFunction.CountableZeros` head.
-/

attribute [aesop safe apply (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.Identity RFunction.CountableZeros.Abs
  RFunction.CountableZeros.Sqrt RFunction.CountableZeros.Power
  RFunction.CountableZeros.NPower RFunction.CountableZeros.Exp
  RFunction.CountableZeros.Ln RFunction.CountableZeros.Sin
  RFunction.CountableZeros.Cos RFunction.CountableZeros.Tan
  RFunction.CountableZeros.Cot RFunction.CountableZeros.Sec
  RFunction.CountableZeros.Csc RFunction.CountableZeros.Sinh
  RFunction.CountableZeros.Cosh RFunction.CountableZeros.Tanh
  RFunction.CountableZeros.Coth RFunction.CountableZeros.Sech
  RFunction.CountableZeros.Csch RFunction.CountableZeros.Arcsin
  RFunction.CountableZeros.Arccos RFunction.CountableZeros.Arctan
  RFunction.CountableZeros.Arccot RFunction.CountableZeros.Arcsec
  RFunction.CountableZeros.Arccsc
  RFunction.CountableZeros.inv RFunction.CountableZeros.rpow
  RFunction.CountableZeros.natPow_zero
  RFunction.CountableZeros.exp_comp RFunction.CountableZeros.sec_comp
  RFunction.CountableZeros.csc_comp RFunction.CountableZeros.cosh_comp
  RFunction.CountableZeros.coth_comp RFunction.CountableZeros.sech_comp
  RFunction.CountableZeros.csch_comp RFunction.CountableZeros.arccot_comp
  RFunction.CountableZeros.arccsc_comp
  Set.countable_empty Set.countable_singleton

attribute [aesop unsafe 90% apply (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.Constant RFunction.CountableZeros.Expow
  RFunction.CountableZeros.Log RFunction.CountableZeros.log_of_log_ne_zero
  RFunction.CountableZeros.neg RFunction.CountableZeros.mul
  RFunction.CountableZeros.div RFunction.CountableZeros.smul
  RFunction.CountableZeros.natPow
  RFunction.CountableZeros.identity_comp RFunction.CountableZeros.abs_comp
  RFunction.CountableZeros.sqrt_comp RFunction.CountableZeros.power_comp
  RFunction.CountableZeros.power_comp_of_nonpos RFunction.CountableZeros.npower_comp
  RFunction.CountableZeros.npower_comp_of_nonpos RFunction.CountableZeros.expow_comp
  RFunction.CountableZeros.ln_comp RFunction.CountableZeros.log_comp
  RFunction.CountableZeros.log_comp_of_log_ne_zero
  RFunction.CountableZeros.sinh_comp RFunction.CountableZeros.tanh_comp
  RFunction.CountableZeros.arcsin_comp RFunction.CountableZeros.arccos_comp
  RFunction.CountableZeros.arctan_comp RFunction.CountableZeros.arcsec_comp
  RFunction.CountableZeros.constant_comp

attribute [aesop unsafe 70% apply (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.comp_of_injOn RFunction.CountableZeros.comp_of_injective
  RFunction.CountableZeros.comp_of_empty RFunction.countable_fiber_of_injOn

attribute [aesop unsafe 60% apply (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.comp_of_countable_fibers

attribute [aesop unsafe 50% apply (rule_sets := [AutoCountableZeros])]
  RFunction.CountableZeros.of_countable_domain RFunction.CountableZeros.of_ne
  RFunction.CountableZeros.of_injOn RFunction.CountableZeros.of_injective

namespace AutoCountableZeros

variable {F G : RFunction} {x : ℝ}

private lemma totalMap (f : ℝ → ℝ) : (total f).map x = f x := rfl

private lemma identityMap : Ident.map x = x := rfl

private lemma constantMap (c : ℝ) : (Const c).map x = c := rfl

private lemma negMap : (-F).map x = -F.map x := rfl

private lemma smulMap (k : ℝ) : (k • F).map x = k * F.map x := rfl

private lemma addMap : (F + G).map x = F.map x + G.map x := rfl

private lemma subMap : (F - G).map x = F.map x - G.map x := rfl

private lemma mulMap : (F * G).map x = F.map x * G.map x := rfl

private lemma divMap : (F / G).map x = F.map x / G.map x := rfl

private lemma invMap : F⁻¹.map x = (F.map x)⁻¹ := rfl

private lemma natPowMap (n : ℕ) : (F ^ n).map x = F.map x ^ n := rfl

private lemma rpowMap : (F ^ G).map x = F.map x ^ G.map x := rfl

private lemma compMap : (F ⊙ G).map x = F.map (G.map x) := rfl

private lemma totalDomain (f : ℝ → ℝ) : x ∈ (total f).domain := Set.mem_univ x

private lemma identityDomain : x ∈ Ident.domain := Set.mem_univ x

private lemma constantDomain (c : ℝ) : x ∈ (Const c).domain := Set.mem_univ x

private lemma sqrtDomain : x ∈ Sqrt.domain ↔ 0 ≤ x := Iff.rfl

private lemma negDomain : x ∈ (-F).domain ↔ x ∈ F.domain := Iff.rfl

private lemma smulDomain (k : ℝ) : x ∈ (k • F).domain ↔ x ∈ F.domain := Iff.rfl

private lemma addDomain : x ∈ (F + G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain := Iff.rfl

private lemma subDomain : x ∈ (F - G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain := Iff.rfl

private lemma mulDomain : x ∈ (F * G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain := Iff.rfl

private lemma divDomain : x ∈ (F / G).domain ↔
    (x ∈ F.domain ∧ x ∈ G.domain) ∧ G.map x ≠ 0 := Iff.rfl

private lemma invDomain : x ∈ F⁻¹.domain ↔ x ∈ F.domain ∧ F.map x ≠ 0 := Iff.rfl

private lemma natPowDomain (n : ℕ) : x ∈ (F ^ n).domain ↔ x ∈ F.domain := Iff.rfl

private lemma rpowDomain : x ∈ (F ^ G).domain ↔
    (x ∈ F.domain ∧ x ∈ G.domain) ∧ 0 < F.map x := Iff.rfl

private lemma compDomain : x ∈ (F ⊙ G).domain ↔
    x ∈ G.domain ∧ G.map x ∈ F.domain := Iff.rfl

attribute [aesop norm simp (rule_sets := [AutoCountableZeros])]
  totalMap identityMap constantMap negMap smulMap addMap subMap mulMap divMap invMap
  natPowMap rpowMap compMap totalDomain identityDomain constantDomain sqrtDomain
  negDomain smulDomain addDomain subDomain mulDomain divDomain invDomain natPowDomain
  rpowDomain compDomain

-- A side-condition rule must close completely before Aesop commits to it.
-- Tactic.run can recover an abort internally, so audit its assigned proof
-- afterwards in MetaM; an empty goal list alone does not guarantee success.
private meta def closeSideCondition : Aesop.RuleTac :=
    Aesop.SingleRuleTac.toRuleTac fun input => do
  let target ← input.goal.getType
  if target.isAppOf ``RFunction.CountableZeros then
    throwError "expected a countable-zeros side condition"
  let goals ← (Lean.Elab.Term.withoutErrToSorry <|
    Lean.Elab.Tactic.run input.goal <| Lean.Elab.Tactic.withoutRecover <|
      Lean.Elab.Tactic.evalTactic (← `(tactic|
    solve
    | auto_side_condition
    | simp only [ln, Real.log_ne_zero]; auto_side_condition
    | norm_cast; omega
    | try dsimp only [Function.Injective, Set.InjOn]
      intros
      try simp only [totalMap, identityMap, constantMap, negMap, smulMap,
        addMap, subMap, mulMap, divMap, invMap, natPowMap, rpowMap, compMap] at *
      auto_side_condition))).run'
  let proof ← Lean.instantiateMVars (Lean.mkMVar input.goal)
  if !goals.isEmpty || proof.hasSorry || proof.hasMVar then
    throwError "side condition was not proved completely"
  return (#[], none, none)

attribute [aesop safe -100 tactic (rule_sets := [AutoCountableZeros])]
  closeSideCondition

end AutoCountableZeros
