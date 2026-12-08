/-
    «Calculus_21».Derivative.Tactics.Derivability
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Derivability

open RFunction

/-
/-! # Derivability Inference for `RFunction` -/

namespace AutoDerivability
variable {F G : RFunction} {x : ℝ}

private theorem derivableAtOfDeriv {d : ℝ} : Deriv F x d → F.isDerivableAt x :=
  fun h => ⟨d, h⟩

private lemma identityDomain
  : x ∈ Ident.domain
:= mem_univ _

attribute [aesop norm simp (rule_sets := [AutoDerivability])] identityDomain

private lemma constantDomain {c : ℝ} : x ∈ (Const c).domain := mem_univ _

attribute [aesop norm simp (rule_sets := [AutoDerivability])] constantDomain

private lemma addDomain
  : x ∈ (F + G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] addDomain

private lemma subDomain
  : x ∈ (F - G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] subDomain

private lemma mulDomain
  : x ∈ (F * G).domain ↔ x ∈ F.domain ∧ x ∈ G.domain
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] mulDomain

private lemma divDomain
  : x ∈ (F / G).domain ↔ (x ∈ F.domain ∧ x ∈ G.domain) ∧ G.map x ≠ 0
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] divDomain

private lemma invDomain
  : x ∈ F⁻¹.domain ↔ x ∈ F.domain ∧ F.map x ≠ 0
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] invDomain

private lemma compDomain
  : x ∈ (F ⊙ G).domain ↔ x ∈ G.domain ∧ G.map x ∈ F.domain
:= by rfl

attribute [aesop norm simp (rule_sets := [AutoDerivability])] compDomain

end AutoDerivability

-- Project existing whole-expression facts before safe operation rules split them.
attribute [aesop safe -10 forward (rule_sets := [AutoDerivability])]
  AutoDerivability.derivableAtOfDeriv

attribute [aesop safe forward (rule_sets := [AutoDerivability])]
  isDerivableIn.at isDerivable.at

attribute [aesop safe apply (rule_sets := [AutoDerivability])]
  Derivability.Constant Derivability.Identity
  Derivability.Neg Derivability.SMul Derivability.Inv Derivability.MSPow
  Derivability.Add Derivability.Sub Derivability.Mul Derivability.Div
  Derivability.Comp
-/

macro "infer_derivability" : tactic => `(tactic|
  aesop
    (rule_sets := [AutoDerivability])
    (config := { useSimpAll := false, terminal := true })
)
script_macro inferDerivability "infer_derivability" => `(tactic| infer_derivability)

attribute [aesop norm unfold (rule_sets := [AutoDerivability])]
  RFunction.isDerivableIn RFunction.isDerivable
