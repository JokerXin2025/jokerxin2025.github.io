/-
    «Calculus_21».Limit.Expr.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».PolyCalc.LimitValue
import «Calculus_21».PolyCalc.AsymptoticExpr
import «Calculus_21».PolyCalc.AsymptoticSyntax
import «Calculus_21».Limit.Defs


namespace Calculus_21

noncomputable section

class GenericLimitExprLaws (C P N U : Prop) where
  finitePred : ℝ → Prop
  evC : C → ℝ
  evC_spec : ∀ hC, finitePred (evC hC)
  finite_exists : ∀ {L}, finitePred L → C
  finite_unique : ∀ {L₁ L₂}, finitePred L₁ → finitePred L₂ → L₁ = L₂
  pos_not_finite : P → ¬ C
  neg_not_finite : N → ¬ C
  infty_not_finite : U → ¬ C
  neg_not_pos : N → ¬ P
  pos_to_infty : P → U
  neg_to_infty : N → U

open Classical in
def GenericLimitExpr (C P N U : Prop) [laws : GenericLimitExprLaws C P N U]
    : LimitValue :=
  if h : C then the (laws.evC h)
  else if P then pos_infty
  else if N then neg_infty
  else if U then infty
  else diverg

open Classical in
def GenericAsymptoticLimitExpr {𝕒 : LimitPosition} {𝕩 : String}
    (F : AsymptoticExpr 𝕒 𝕩) (C P N U : RFunction → Prop)
    [∀ f, GenericLimitExprLaws (C f) (P f) (N f) (U f)]
    : LimitValue :=
    if h : ∃ A : LimitValue, ∀ g ∈ F.sem,
        GenericLimitExpr (C g) (P g) (N g) (U g) = A
    then choose h
    else unknown

/-
instance : GenericLimitExprLaws
    (a.converges)
    (SeqLimitPosInfty a)
    (SeqLimitNegInfty a)
    (SeqLimitInfty a)
where
  finitePred := SeqLimit a
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := SeqLimit.unique _
  pos_not_finite := sorry -- SeqLimitPosInfty.notFinite
  neg_not_finite := sorry -- SeqLimitNegInfty.notFinite
  infty_not_finite := sorry -- SeqLimitInfty.notFinite
  neg_not_pos := sorry -- SeqLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- SeqLimitPosInfty.toSeqLimitInfty
  neg_to_infty := sorry -- SeqLimitNegInfty.toSeqLimitInfty

def SeqLimitExpr : LimitValue :=
  GenericLimitExpr
    (a.converges)
    (SeqLimitPosInfty a)
    (SeqLimitNegInfty a)
    (SeqLimitInfty a)

notation "limₙ " => SeqLimitExpr

decl_info SeqLimitExpr {
  name := "Sequence Limit Expression",
  tags := ["_Expr_", "Sequence", "SeqLimitExpr"]
}

-/

instance {x₀ : ℝ} {f : RFunction} : GenericLimitExprLaws
    (f.convergesAt x₀)
    (FuncLimitPosInfty f x₀)
    (FuncLimitNegInfty f x₀)
    (FuncLimitInfty f x₀)
where
  finitePred := FuncLimit f x₀
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := FuncLimit.unique
  pos_not_finite := sorry -- FuncLimitPosInfty.notFinite
  neg_not_finite := sorry -- FuncLimitNegInfty.notFinite
  infty_not_finite := sorry -- FuncLimitInfty.notFinite
  neg_not_pos := sorry -- FuncLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- FuncLimitPosInfty.toFuncLimitInfty
  neg_to_infty := sorry -- FuncLimitNegInfty.toFuncLimitInfty

instance {x₀ : ℝ} {f : RFunction} : GenericLimitExprLaws
    (f.leftConvergesAt x₀)
    (LeftLimitPosInfty f x₀)
    (LeftLimitNegInfty f x₀)
    (LeftLimitInfty f x₀)
where
  finitePred := LeftLimit f x₀
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := LeftLimit.unique
  pos_not_finite := sorry -- LeftLimitPosInfty.notFinite
  neg_not_finite := sorry -- LeftLimitNegInfty.notFinite
  infty_not_finite := sorry -- LeftLimitInfty.notFinite
  neg_not_pos := sorry -- LeftLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- LeftLimitPosInfty.toLeftLimitInfty
  neg_to_infty := sorry -- LeftLimitNegInfty.toLeftLimitInfty

instance {x₀ : ℝ} {f : RFunction} : GenericLimitExprLaws
    (f.rightConvergesAt x₀)
    (RightLimitPosInfty f x₀)
    (RightLimitNegInfty f x₀)
    (RightLimitInfty f x₀)
where
  finitePred := RightLimit f x₀
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := RightLimit.unique
  pos_not_finite := sorry -- RightLimitPosInfty.notFinite
  neg_not_finite := sorry -- RightLimitNegInfty.notFinite
  infty_not_finite := sorry -- RightLimitInfty.notFinite
  neg_not_pos := sorry -- RightLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- RightLimitPosInfty.toRightLimitInfty
  neg_to_infty := sorry -- RightLimitNegInfty.toRightLimitInfty

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtPosInfty)
    (PosInftyLimitPosInfty f)
    (PosInftyLimitNegInfty f)
    (PosInftyLimitInfty f)
where
  finitePred := PosInftyLimit f
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := PosInftyLimit.unique
  pos_not_finite := sorry -- PosInftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- PosInftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- PosInftyLimitInfty.notFinite
  neg_not_pos := sorry -- PosInftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- PosInftyLimitPosInfty.toPosInftyLimitInfty
  neg_to_infty := sorry -- PosInftyLimitNegInfty.toPosInftyLimitInfty

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtNegInfty)
    (NegInftyLimitPosInfty f)
    (NegInftyLimitNegInfty f)
    (NegInftyLimitInfty f)
where
  finitePred := NegInftyLimit f
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := NegInftyLimit.unique
  pos_not_finite := sorry -- NegInftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- NegInftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- NegInftyLimitInfty.notFinite
  neg_not_pos := sorry -- NegInftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- NegInftyLimitPosInfty.toNegInftyLimitInfty
  neg_to_infty := sorry -- NegInftyLimitNegInfty.toNegInftyLimitInfty

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtInfty)
    (InftyLimitPosInfty f)
    (InftyLimitNegInfty f)
    (InftyLimitInfty f)
where
  finitePred := InftyLimit f
  evC := Classical.choose
  evC_spec := Classical.choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := InftyLimit.unique
  pos_not_finite := sorry -- InftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- InftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- InftyLimitInfty.notFinite
  neg_not_pos := sorry -- InftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- InftyLimitPosInfty.toInftyLimitInfty
  neg_to_infty := sorry -- InftyLimitNegInfty.toInftyLimitInfty

private def LimitExpr (𝕒 : LimitPosition) (𝕩 : String)
    (F : AsymptoticExpr 𝕒 𝕩) : LimitValue :=
  match 𝕒 with
  | .both x₀ =>
      GenericAsymptoticLimitExpr F
        (·.convergesAt x₀)
        (FuncLimitPosInfty · x₀)
        (FuncLimitNegInfty · x₀)
        (FuncLimitInfty · x₀)
  | .left x₀ =>
      GenericAsymptoticLimitExpr F
        (·.leftConvergesAt x₀)
        (LeftLimitPosInfty · x₀)
        (LeftLimitNegInfty · x₀)
        (LeftLimitInfty · x₀)
  | .right x₀ =>
      GenericAsymptoticLimitExpr F
        (·.rightConvergesAt x₀)
        (RightLimitPosInfty · x₀)
        (RightLimitNegInfty · x₀)
        (RightLimitInfty · x₀)
  | .posInfty =>
      GenericAsymptoticLimitExpr F
        (·.convergesAtPosInfty)
        (PosInftyLimitPosInfty ·)
        (PosInftyLimitNegInfty ·)
        (PosInftyLimitInfty ·)
  | .negInfty =>
      GenericAsymptoticLimitExpr F
        (·.convergesAtNegInfty)
        (NegInftyLimitPosInfty ·)
        (NegInftyLimitNegInfty ·)
        (NegInftyLimitInfty ·)
  | .unsignedInfty =>
      GenericAsymptoticLimitExpr F
        (·.convergesAtInfty)
        (InftyLimitPosInfty ·)
        (InftyLimitNegInfty ·)
        (InftyLimitInfty ·)

decl_info LimitExpr {
  names := [ en => "limit expression" ; zh => "极限表达式" ],
  templates := [
    "common" => template% ${ r"\lim\limits_{" arg(1) r"\to " arg(0) r"}" arg(2) }$
    "lim_" => template% ${ r"\lim_{" arg(1) r"\to " arg(0) r"}" arg(2) }$ ] }

syntax "lim " term:arg asymExpr:max : term
syntax "lim[" ident "]" term:arg asymExpr:max : term

macro_rules
  | `(lim $𝕒:term $F:asymExpr) => `(LimitExpr $𝕒 "x" (asym[$𝕒] x ↦ $F))
  | `(lim[$𝕩:ident] $𝕒:term $F:asymExpr) =>
    `(LimitExpr $𝕒 $(Lean.quote 𝕩.getId.toString) (asym[$𝕒] $𝕩 ↦ $F))

end

section
variable {f : RFunction} {x₀ L : ℝ}

lemma FuncLimit.lim
  : FuncLimit f x₀ L → lim x₀ (f x) = the L
:= sorry

lemma FuncLimitPosInfty.lim
  : FuncLimitPosInfty f x₀ → lim x₀ (f x) = pos_infty
:= sorry

lemma FuncLimitNegInfty.lim
  : FuncLimitNegInfty f x₀ → lim x₀ (f x) = neg_infty
:= sorry

lemma FuncLimitInfty.lim
  : FuncLimitInfty f x₀ → lim x₀ (f x) =. infty
:= sorry

lemma RFunction.divergesAt.lim
  : f.divergesAt x₀ → lim x₀ (f x) =. diverg
:= sorry

lemma LeftLimit.lim
  : LeftLimit f x₀ L → lim x₀⁻ (f x) = the L
:= sorry

lemma LeftLimitPosInfty.lim
  : LeftLimitPosInfty f x₀ → lim x₀⁻ (f x) = pos_infty
:= sorry

lemma LeftLimitNegInfty.lim
  : LeftLimitNegInfty f x₀ → lim x₀⁻ (f x) = neg_infty
:= sorry

lemma LeftLimitInfty.lim
  : LeftLimitInfty f x₀ → lim x₀⁻ (f x) =. infty
:= sorry

lemma RFunction.leftDivergesAt.lim
  : f.leftDivergesAt x₀ → lim x₀⁻ (f x) =. diverg
:= sorry

lemma RightLimit.lim
  : RightLimit f x₀ L → lim x₀⁺ (f x) = the L
:= sorry

lemma RightLimitPosInfty.lim
  : RightLimitPosInfty f x₀ → lim x₀⁺ (f x) = pos_infty
:= sorry

lemma RightLimitNegInfty.lim
  : RightLimitNegInfty f x₀ → lim x₀⁺ (f x) = neg_infty
:= sorry

lemma RightLimitInfty.lim
  : RightLimitInfty f x₀ → lim x₀⁺ (f x) =. infty
:= sorry

lemma RFunction.rightDivergesAt.lim
  : f.rightDivergesAt x₀ → lim x₀⁺ (f x) =. diverg
:= sorry

lemma PosInftyLimit.lim
  : PosInftyLimit f L → lim +∞ (f x) = the L
:= sorry

lemma PosInftyLimitPosInfty.lim
  : PosInftyLimitPosInfty f → lim +∞ (f x) = pos_infty
:= sorry

lemma PosInftyLimitNegInfty.lim
  : PosInftyLimitNegInfty f → lim +∞ (f x) = neg_infty
:= sorry

lemma PosInftyLimitInfty.lim
  : PosInftyLimitInfty f → lim +∞ (f x) =. infty
:= sorry

lemma RFunction.divergesAtPosInfty.lim
  : f.divergesAtPosInfty → lim +∞ (f x) =. diverg
:= sorry

lemma NegInftyLimit.lim
  : NegInftyLimit f L → lim -∞ (f x) = the L
:= sorry

lemma NegInftyLimitPosInfty.lim
  : NegInftyLimitPosInfty f → lim -∞ (f x) = pos_infty
:= sorry

lemma NegInftyLimitNegInfty.lim
  : NegInftyLimitNegInfty f → lim -∞ (f x) = neg_infty
:= sorry

lemma NegInftyLimitInfty.lim
  : NegInftyLimitInfty f → lim -∞ (f x) =. infty
:= sorry

lemma RFunction.divergesAtNegInfty.lim
  : f.divergesAtNegInfty → lim -∞ (f x) =. diverg
:= sorry

lemma InftyLimit.lim
  : InftyLimit f L → lim ∞ (f x) = the L
:= sorry

lemma InftyLimitPosInfty.lim
  : InftyLimitPosInfty f → lim ∞ (f x) = pos_infty
:= sorry

lemma InftyLimitNegInfty.lim
  : InftyLimitNegInfty f → lim ∞ (f x) = neg_infty
:= sorry

lemma InftyLimitInfty.lim
  : InftyLimitInfty f → lim ∞ (f x) =. infty
:= sorry

lemma RFunction.divergesAtInfty.lim
  : f.divergesAtInfty → lim ∞ (f x) =. diverg
:= sorry

lemma FuncLimit_of_lim
  : lim x₀ (f x) = the L → FuncLimit f x₀ L
:= sorry

lemma FuncLimitPosInfty_of_lim
  : lim x₀ (f x) = pos_infty → FuncLimitPosInfty f x₀
:= sorry

lemma FuncLimitNegInfty_of_lim
  : lim x₀ (f x) = neg_infty → FuncLimitNegInfty f x₀
:= sorry

lemma FuncLimitInfty_of_lim
  : lim x₀ (f x) =. infty → FuncLimitInfty f x₀
:= sorry

lemma divergesAt_of_lim
  : lim x₀ (f x) =. diverg → f.divergesAt x₀
:= sorry

lemma LeftLimit_of_lim
  : lim x₀⁻ (f x) = the L → LeftLimit f x₀ L
:= sorry

lemma LeftLimitPosInfty_of_lim
  : lim x₀⁻ (f x) = pos_infty → LeftLimitPosInfty f x₀
:= sorry

lemma LeftLimitNegInfty_of_lim
  : lim x₀⁻ (f x) = neg_infty → LeftLimitNegInfty f x₀
:= sorry

lemma LeftLimitInfty_of_lim
  : lim x₀⁻ (f x) =. infty → LeftLimitInfty f x₀
:= sorry

lemma leftDivergesAt_of_lim
  : lim x₀⁻ (f x) =. diverg → f.leftDivergesAt x₀
:= sorry

lemma RightLimit_of_lim
  : lim x₀⁺ (f x) = the L → RightLimit f x₀ L
:= sorry

lemma RightLimitPosInfty_of_lim
  : lim x₀⁺ (f x) = pos_infty → RightLimitPosInfty f x₀
:= sorry

lemma RightLimitNegInfty_of_lim
  : lim x₀⁺ (f x) = neg_infty → RightLimitNegInfty f x₀
:= sorry

lemma RightLimitInfty_of_lim
  : lim x₀⁺ (f x) =. infty → RightLimitInfty f x₀
:= sorry

lemma rightDivergesAt_of_lim
  : lim x₀⁺ (f x) =. diverg → f.rightDivergesAt x₀
:= sorry

lemma PosInftyLimit_of_lim
  : lim +∞ (f x) = the L → PosInftyLimit f L
:= sorry

lemma PosInftyLimitPosInfty_of_lim
  : lim +∞ (f x) = pos_infty → PosInftyLimitPosInfty f
:= sorry

lemma PosInftyLimitNegInfty_of_lim
  : lim +∞ (f x) = neg_infty → PosInftyLimitNegInfty f
:= sorry

lemma PosInftyLimitInfty_of_lim
  : lim +∞ (f x) =. infty → PosInftyLimitInfty f
:= sorry

lemma divergesAtPosInfty_of_lim
  : lim +∞ (f x) =. diverg → f.divergesAtPosInfty
:= sorry

lemma NegInftyLimit_of_lim
  : lim -∞ (f x) = the L → NegInftyLimit f L
:= sorry

lemma NegInftyLimitPosInfty_of_lim
  : lim -∞ (f x) = pos_infty → NegInftyLimitPosInfty f
:= sorry

lemma NegInftyLimitNegInfty_of_lim
  : lim -∞ (f x) = neg_infty → NegInftyLimitNegInfty f
:= sorry

lemma NegInftyLimitInfty_of_lim
  : lim -∞ (f x) =. infty → NegInftyLimitInfty f
:= sorry

lemma divergesAtNegInfty_of_lim
  : lim -∞ (f x) =. diverg → f.divergesAtNegInfty
:= sorry

lemma InftyLimit_of_lim
  : lim ∞ (f x) = the L → InftyLimit f L
:= sorry

lemma InftyLimitPosInfty_of_lim
  : lim ∞ (f x) = pos_infty → InftyLimitPosInfty f
:= sorry

lemma InftyLimitNegInfty_of_lim
  : lim ∞ (f x) = neg_infty → InftyLimitNegInfty f
:= sorry

lemma InftyLimitInfty_of_lim
  : lim ∞ (f x) =. infty → InftyLimitInfty f
:= sorry

lemma divergesAtInfty_of_lim
  : lim ∞ (f x) =. diverg → f.divergesAtInfty
:= sorry

end

class AutoContinuousLimit (f : RFunction) (𝕒 : LimitPosition)
    (cond : outParam Prop) (val : outParam ℝ) where
  eq : cond → lim 𝕒 (f x) = the val

end Calculus_21
