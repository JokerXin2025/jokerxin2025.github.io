/-
    «Calculus_21».Limit.Expr.Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Limit.Defs

open Calculus_21


inductive LimitValue
| finite (a : ℝ)
| posInfty
| negInfty
| unsignedInfty
| divergence
| unknown

instance : Coe ℝ' LimitValue where coe := fun
| .val a  => .finite a
| .undef  => .divergence

decl_info wrapper LimitValue.finite 0
decl_info templates LimitValue.posInfty + [{
  label := "common", content := template%:100 ${ r"+\infty" }$
}]
decl_info templates LimitValue.negInfty + [{
  label := "common", content := template%:100 ${ r"+\infty" }$
}]
decl_info templates LimitValue.unsignedInfty + [{
  label := "common", content := template%:100 ${ r"\infty" }$
}]
decl_info templates LimitValue.divergence + [{
  label := "common", lang := zh, content := template%:100 { "发散" }
}]
decl_info templates LimitValue.unknown + [{
  label := "common", content := template%:100 { "?" }
}]

namespace LimitValue

inductive fallbackCore : LimitValue → LimitValue → Prop
| infty_divergence : fallbackCore .unsignedInfty .divergence
| pos_infty_infty : fallbackCore .posInfty .unsignedInfty
| neg_infty_infty : fallbackCore .negInfty .unsignedInfty
| unknown (A : LimitValue) : fallbackCore A .unknown

def isProper : LimitValue → Prop
| finite _  => True
| _         => False

instance : PolySystem LimitValue where
  fallbackCore := fallbackCore

instance : PolySystemWithTop LimitValue where
  top := .unknown
  terminal := fun x => PolyCalc.pe_of_fallbackCore <| .unknown x

instance : PolySystemWithProper LimitValue where
  isProper := isProper
  rigid A B := fun h _ => by cases B <;> cases h <;> trivial

instance : PolySystemWithProperCtor LimitValue ℝ where
  ctor := .finite
  ctor_isProper _ := by constructor

notation "pos_infty"  => LimitValue.posInfty
notation "+∞"         => LimitValue.posInfty
notation "neg_infty"  => LimitValue.negInfty
notation "-∞"         => LimitValue.negInfty
notation "infty"      => LimitValue.unsignedInfty
notation "∞"          => LimitValue.unsignedInfty
notation "diverg"     => LimitValue.divergence

end LimitValue


open Classical in section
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

def GenericLimitExpr (C P N U : Prop) [laws : GenericLimitExprLaws C P N U]
    : LimitValue :=
  if h : C then the (laws.evC h)
  else if P then pos_infty
  else if N then neg_infty
  else if U then infty
  else diverg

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
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := FuncLimit.unique _
  pos_not_finite := sorry -- FuncLimitPosInfty.notFinite
  neg_not_finite := sorry -- FuncLimitNegInfty.notFinite
  infty_not_finite := sorry -- FuncLimitInfty.notFinite
  neg_not_pos := sorry -- FuncLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- FuncLimitPosInfty.toFuncLimitInfty
  neg_to_infty := sorry -- FuncLimitNegInfty.toFuncLimitInfty

def FuncLimitExpr (x₀ : ℝ) (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.convergesAt x₀)
    (FuncLimitPosInfty f x₀)
    (FuncLimitNegInfty f x₀)
    (FuncLimitInfty f x₀)

decl_info FuncLimitExpr {
  -- name := "Function Limit Expression",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(1,1) r"\to " arg(0) r"}" body(1,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(1,1) $ "在" $ binder(1,1) r"\to " arg(0) $ "处的极限" }
  }]
}

instance {x₀ : ℝ} {f : RFunction} : GenericLimitExprLaws
    (f.leftConvergesAt x₀)
    (LeftLimitPosInfty f x₀)
    (LeftLimitNegInfty f x₀)
    (LeftLimitInfty f x₀)
where
  finitePred := LeftLimit f x₀
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := LeftLimit.unique _
  pos_not_finite := sorry -- LeftLimitPosInfty.notFinite
  neg_not_finite := sorry -- LeftLimitNegInfty.notFinite
  infty_not_finite := sorry -- LeftLimitInfty.notFinite
  neg_not_pos := sorry -- LeftLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- LeftLimitPosInfty.toLeftLimitInfty
  neg_to_infty := sorry -- LeftLimitNegInfty.toLeftLimitInfty

def LeftLimitExpr (x₀ : ℝ) (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.leftConvergesAt x₀)
    (LeftLimitPosInfty f x₀)
    (LeftLimitNegInfty f x₀)
    (LeftLimitInfty f x₀)

decl_info LeftLimitExpr {
  -- name := "(Function's) Left Limit Expression",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(1,1) r"\to " arg(0) r"^-}" body(1,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(1,1) $ "在" $ binder(1,1) r"\to " arg(0) r"^-" $ "处的左极限" }
  }]
}

instance {x₀ : ℝ} {f : RFunction} : GenericLimitExprLaws
    (f.rightConvergesAt x₀)
    (RightLimitPosInfty f x₀)
    (RightLimitNegInfty f x₀)
    (RightLimitInfty f x₀)
where
  finitePred := RightLimit f x₀
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := RightLimit.unique _
  pos_not_finite := sorry -- RightLimitPosInfty.notFinite
  neg_not_finite := sorry -- RightLimitNegInfty.notFinite
  infty_not_finite := sorry -- RightLimitInfty.notFinite
  neg_not_pos := sorry -- RightLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- RightLimitPosInfty.toRightLimitInfty
  neg_to_infty := sorry -- RightLimitNegInfty.toRightLimitInfty

def RightLimitExpr (x₀ : ℝ) (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.rightConvergesAt x₀)
    (RightLimitPosInfty f x₀)
    (RightLimitNegInfty f x₀)
    (RightLimitInfty f x₀)

decl_info RightLimitExpr {
  -- name := "(Function's) Right Limit Expression",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(1,1) r"\to " arg(0) r"^+}" body(1,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(1,1) $ "在" $ binder(1,1) r"\to " arg(0) r"^+" $ "处的右极限" }
  }]
}

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtPosInfty)
    (PosInftyLimitPosInfty f)
    (PosInftyLimitNegInfty f)
    (PosInftyLimitInfty f)
where
  finitePred := PosInftyLimit f
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := PosInftyLimit.unique _
  pos_not_finite := sorry -- PosInftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- PosInftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- PosInftyLimitInfty.notFinite
  neg_not_pos := sorry -- PosInftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- PosInftyLimitPosInfty.toPosInftyLimitInfty
  neg_to_infty := sorry -- PosInftyLimitNegInfty.toPosInftyLimitInfty

def PosInftyLimitExpr (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.convergesAtPosInfty)
    (PosInftyLimitPosInfty f)
    (PosInftyLimitNegInfty f)
    (PosInftyLimitInfty f)

decl_info PosInftyLimitExpr {
  -- name := "(Function's) Limit Expression at Positive Infinity",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(0,1) r"\to+\infty}" body(0,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(0,1) $ "在正无穷处的极限" }
  }]
}

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtNegInfty)
    (NegInftyLimitPosInfty f)
    (NegInftyLimitNegInfty f)
    (NegInftyLimitInfty f)
where
  finitePred := NegInftyLimit f
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := NegInftyLimit.unique _
  pos_not_finite := sorry -- NegInftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- NegInftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- NegInftyLimitInfty.notFinite
  neg_not_pos := sorry -- NegInftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- NegInftyLimitPosInfty.toNegInftyLimitInfty
  neg_to_infty := sorry -- NegInftyLimitNegInfty.toNegInftyLimitInfty

def NegInftyLimitExpr (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.convergesAtNegInfty)
    (NegInftyLimitPosInfty f)
    (NegInftyLimitNegInfty f)
    (NegInftyLimitInfty f)

decl_info NegInftyLimitExpr {
  -- name := "(Function's) Limit Expression at Negative Infinity",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(0,1) r"\to-\infty}" body(0,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(0,1) $ "在负无穷处的极限" }
  }]
}

instance {f : RFunction} : GenericLimitExprLaws
    (f.convergesAtInfty)
    (InftyLimitPosInfty f)
    (InftyLimitNegInfty f)
    (InftyLimitInfty f)
where
  finitePred := InftyLimit f
  evC := choose
  evC_spec := choose_spec
  finite_exists := (⟨_, ·⟩)
  finite_unique := InftyLimit.unique _
  pos_not_finite := sorry -- InftyLimitPosInfty.notFinite
  neg_not_finite := sorry -- InftyLimitNegInfty.notFinite
  infty_not_finite := sorry -- InftyLimitInfty.notFinite
  neg_not_pos := sorry -- InftyLimitNegInfty.notPosInfty
  pos_to_infty := sorry -- InftyLimitPosInfty.toInftyLimitInfty
  neg_to_infty := sorry -- InftyLimitNegInfty.toInftyLimitInfty

def InftyLimitExpr (f : RFunction) : LimitValue :=
  GenericLimitExpr
    (f.convergesAtInfty)
    (InftyLimitPosInfty f)
    (InftyLimitNegInfty f)
    (InftyLimitInfty f)

decl_info InftyLimitExpr {
  -- name := "(Function's) Limit Expression at Infinity",
  templates := [{
    label := "common", content :=
    template% ${ r"\lim\limits_{" binder(0,1) r"\to\infty}" body(0,1) }$
  }, {
    label := "limit", lang := zh, content :=
    template% { "函数" $ body(0,1) $ "在无穷远处的极限" }
  }]
}

end
end

-- notation "limₙ "              => SeqLimitExpr
notation "lim "               => FuncLimitExpr
notation "lim₋ "              => LeftLimitExpr
notation "lim₊ "              => RightLimitExpr
notation "lim " " pos_infty " => PosInftyLimitExpr
notation "lim " " +∞ "        => PosInftyLimitExpr
notation "lim " " neg_infty " => NegInftyLimitExpr
notation "lim " " -∞ "        => NegInftyLimitExpr
notation "lim " " infty "     => InftyLimitExpr
notation "lim " " ∞ "         => InftyLimitExpr
