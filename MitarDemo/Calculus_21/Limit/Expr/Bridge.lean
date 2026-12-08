/-
    «Calculus_21».Limit.Expr.Bridge
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Algebra


section
variable (C P N U : Prop) [laws : GenericLimitExprLaws C P N U] {A : LimitValue}

private def GenericLimitExprSem : LimitValue → Prop
| the L     => laws.finitePred L
| pos_infty => P
| neg_infty => N
| infty     => U ∧ ¬ P ∧ ¬ N
| diverg    => ¬ C ∧ ¬ U
| unknown   => False

private lemma GenericLimitExprBridge
  : GenericLimitExpr C P N U = A ↔ GenericLimitExprSem C P N U A
:= by
  by_cases hC : C
  · have hP : ¬ P := (laws.pos_not_finite · hC)
    have hN : ¬ N := (laws.neg_not_finite · hC)
    have hU : ¬ U := (laws.infty_not_finite · hC)
    have hfinite : ∀ L, laws.finitePred L ↔ laws.evC hC = L := by
      intro _
      constructor
      · exact laws.finite_unique (laws.evC_spec hC)
      · exact (· ▸ laws.evC_spec hC)
    cases A <;> simp [GenericLimitExpr, GenericLimitExprSem,
      PolySystemWithProperCtor.ctor, hC, hP, hN, hU, hfinite]
  · have hfinite : ∀ L, ¬ laws.finitePred L := fun _ h => hC (laws.finite_exists h)
    by_cases hP : P
    · have hN : ¬ N := (laws.neg_not_pos · hP)
      have hU : U := laws.pos_to_infty hP
      cases A <;>
        simp [GenericLimitExpr, GenericLimitExprSem, hC, hP, hN, hU, hfinite]
    · by_cases hN : N
      · have hU : U := laws.neg_to_infty hN
        cases A <;>
          simp [GenericLimitExpr, GenericLimitExprSem, hC, hP, hN, hU, hfinite]
      · by_cases hU : U <;> cases A <;>
          simp [GenericLimitExpr, GenericLimitExprSem, hC, hP, hN, hU, hfinite]

end

local macro "init_seq" a:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws ($a).converges (SeqLimitPosInfty $a)
      (SeqLimitNegInfty $a) (SeqLimitInfty $a) := inferInstance
)

local macro "init_func" f:ident x₀:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws (($f).convergesAt $x₀)
      (FuncLimitPosInfty $f $x₀) (FuncLimitNegInfty $f $x₀)
      (FuncLimitInfty $f $x₀) := inferInstance
)

local macro "init_left" f:ident x₀:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws (($f).leftConvergesAt $x₀)
      (LeftLimitPosInfty $f $x₀) (LeftLimitNegInfty $f $x₀)
      (LeftLimitInfty $f $x₀) := inferInstance
)

local macro "init_right" f:ident x₀:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws (($f).rightConvergesAt $x₀)
      (RightLimitPosInfty $f $x₀) (RightLimitNegInfty $f $x₀)
      (RightLimitInfty $f $x₀) := inferInstance
)

local macro "init_pos_infty" f:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws ($f).convergesAtPosInfty
      (PosInftyLimitPosInfty $f) (PosInftyLimitNegInfty $f)
      (PosInftyLimitInfty $f) := inferInstance
)

local macro "init_neg_infty" f:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws ($f).convergesAtNegInfty
      (NegInftyLimitPosInfty $f) (NegInftyLimitNegInfty $f)
      (NegInftyLimitInfty $f) := inferInstance
)

local macro "init_infty" f:ident laws:ident : tactic => `(tactic|
  letI $laws : GenericLimitExprLaws ($f).convergesAtInfty
      (InftyLimitPosInfty $f) (InftyLimitNegInfty $f)
      (InftyLimitInfty $f) := inferInstance
)

local macro "implement_infty" h:ident laws:ident : tactic => `(tactic| focus
  rcases Relation.ReflTransGen.cases_tail $h with h | ⟨_, h, hstep⟩
  · exact GenericLimitExprBridge _ _ _ _ |>.mp h.symm |>.1
  cases hstep with
  | pos_infty_infty =>
      rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, _⟩
      · exact ($laws).pos_to_infty <| GenericLimitExprBridge _ _ _ _ |>.mp h.symm
      · trivial
  | neg_infty_infty =>
      rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, _⟩
      · exact ($laws).neg_to_infty <| GenericLimitExprBridge _ _ _ _ |>.mp h.symm
      · trivial
)

local macro "implement_diverg" h:ident laws:ident : tactic => `(tactic| focus
  rcases Relation.ReflTransGen.cases_tail $h with h | ⟨_, h, hstep⟩
  · exact GenericLimitExprBridge _ _ _ _ |>.mp h.symm |>.1
  cases hstep
  apply ($laws).infty_not_finite
  implement_infty h $laws
)

open PolyCalc in
local macro "deriving_bridge₁" args:ident* : term => do
  match args.toList with
  | [] => `(term| (GenericLimitExprBridge _ _ _ _ |>.mpr ·))
  | [f] => `(term| by
      first
      | guard_target = _ → _ =. ∞
        intro h
        first
        | guard_target =ₛ limₙ $f =. ∞
          by_cases hP : SeqLimitPosInfty $f
        | guard_target =ₛ lim +∞ $f =. ∞
          by_cases hP : PosInftyLimitPosInfty $f
        | guard_target =ₛ lim -∞ $f =. ∞
          by_cases hP : NegInftyLimitPosInfty $f
        | guard_target =ₛ lim ∞ $f =. ∞
          by_cases hP : InftyLimitPosInfty $f
        · trans +∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hP
          · exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ limₙ $f =. ∞
          by_cases hN : SeqLimitNegInfty $f
        | guard_target =ₛ lim +∞ $f =. ∞
          by_cases hN : PosInftyLimitNegInfty $f
        | guard_target =ₛ lim -∞ $f =. ∞
          by_cases hN : NegInftyLimitNegInfty $f
        | guard_target =ₛ lim ∞ $f =. ∞
          by_cases hN : InftyLimitNegInfty $f
        · trans -∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hN
          · exact pe_of_fallbackCore (by constructor)
        exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨h, hP, hN⟩
      | guard_target = _ → _ =. diverg
        intro h
        first
        | guard_target =ₛ limₙ $f =. diverg
          by_cases hP : SeqLimitPosInfty $f
        | guard_target =ₛ lim +∞ $f =. diverg
          by_cases hP : PosInftyLimitPosInfty $f
        | guard_target =ₛ lim -∞ $f =. diverg
          by_cases hP : NegInftyLimitPosInfty $f
        | guard_target =ₛ lim ∞ $f =. diverg
          by_cases hP : InftyLimitPosInfty $f
        · trans +∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hP
          · trans ∞ <;> exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ limₙ $f =. diverg
          by_cases hN : SeqLimitNegInfty $f
        | guard_target =ₛ lim +∞ $f =. diverg
          by_cases hN : PosInftyLimitNegInfty $f
        | guard_target =ₛ lim -∞ $f =. diverg
          by_cases hN : NegInftyLimitNegInfty $f
        | guard_target =ₛ lim ∞ $f =. diverg
          by_cases hN : InftyLimitNegInfty $f
        · trans -∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hN
          · trans ∞ <;> exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ limₙ $f =. diverg
          by_cases hU : SeqLimitInfty $f
        | guard_target =ₛ lim +∞ $f =. diverg
          by_cases hU : PosInftyLimitInfty $f
        | guard_target =ₛ lim -∞ $f =. diverg
          by_cases hU : NegInftyLimitInfty $f
        | guard_target =ₛ lim ∞ $f =. diverg
          by_cases hU : InftyLimitInfty $f
        · trans ∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨hU, hP, hN⟩
          · exact pe_of_fallbackCore (by constructor)
        exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨h, hU⟩
  )
  | [f, x₀] => `(term| by
      first
      | guard_target = _ → _ =. ∞
        intro h
        first
        | guard_target =ₛ lim $x₀ $f =. ∞
          by_cases hP : FuncLimitPosInfty $f $x₀
        | guard_target =ₛ lim₋ $x₀ $f =. ∞
          by_cases hP : LeftLimitPosInfty $f $x₀
        | guard_target =ₛ lim₊ $x₀ $f =. ∞
          by_cases hP : RightLimitPosInfty $f $x₀
        · trans +∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hP
          · exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ lim $x₀ $f =. ∞
          by_cases hN : FuncLimitNegInfty $f $x₀
        | guard_target =ₛ lim₋ $x₀ $f =. ∞
          by_cases hN : LeftLimitNegInfty $f $x₀
        | guard_target =ₛ lim₊ $x₀ $f =. ∞
          by_cases hN : RightLimitNegInfty $f $x₀
        · trans -∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hN
          · exact pe_of_fallbackCore (by constructor)
        exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨h, hP, hN⟩
      | guard_target = _ → _ =. diverg
        intro h
        first
        | guard_target =ₛ lim $x₀ $f =. diverg
          by_cases hP : FuncLimitPosInfty $f $x₀
        | guard_target =ₛ lim₋ $x₀ $f =. diverg
          by_cases hP : LeftLimitPosInfty $f $x₀
        | guard_target =ₛ lim₊ $x₀ $f =. diverg
          by_cases hP : RightLimitPosInfty $f $x₀
        · trans +∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hP
          · trans ∞ <;> exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ lim $x₀ $f =. diverg
          by_cases hN : FuncLimitNegInfty $f $x₀
        | guard_target =ₛ lim₋ $x₀ $f =. diverg
          by_cases hN : LeftLimitNegInfty $f $x₀
        | guard_target =ₛ lim₊ $x₀ $f =. diverg
          by_cases hN : RightLimitNegInfty $f $x₀
        · trans -∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr hN
          · trans ∞ <;> exact pe_of_fallbackCore (by constructor)
        first
        | guard_target =ₛ lim $x₀ $f =. diverg
          by_cases hU : FuncLimitInfty $f $x₀
        | guard_target =ₛ lim₋ $x₀ $f =. diverg
          by_cases hU : LeftLimitInfty $f $x₀
        | guard_target =ₛ lim₊ $x₀ $f =. diverg
          by_cases hU : RightLimitInfty $f $x₀
        · trans ∞
          · exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨hU, hP, hN⟩
          · exact pe_of_fallbackCore (by constructor)
        exact pe_of_eq <| GenericLimitExprBridge _ _ _ _ |>.mpr ⟨h, hU⟩
  )
  | _ => Lean.Macro.throwError "unexpected syntax"

local macro "deriving_bridge₂" args:ident* : term =>
  match args.toList with
  | [] => `(term| (GenericLimitExprBridge _ _ _ _ |>.mp ·))
  | [f] => `(term| by
      intro h
      first
      | guard_target =ₛ SeqLimitInfty $f; init_seq $f laws
      | guard_target =ₛ ($f).diverges; init_seq $f laws
      | guard_target =ₛ PosInftyLimitInfty $f; init_pos_infty $f laws
      | guard_target =ₛ ($f).divergesAtPosInfty; init_pos_infty $f laws
      | guard_target =ₛ NegInftyLimitInfty $f; init_neg_infty $f laws
      | guard_target =ₛ ($f).divergesAtNegInfty; init_neg_infty $f laws
      | guard_target =ₛ InftyLimitInfty $f; init_infty $f laws
      | guard_target =ₛ ($f).divergesAtInfty; init_infty $f laws
      first
      | implement_infty h laws
      | implement_diverg h laws
  )
  | [f, x₀] => `(term| by
      intro h
      first
      | guard_target =ₛ FuncLimitInfty $f $x₀; init_func $f $x₀ laws
      | guard_target =ₛ ($f).divergesAt $x₀; init_func $f $x₀ laws
      | guard_target =ₛ LeftLimitInfty $f $x₀; init_left $f $x₀ laws
      | guard_target =ₛ ($f).leftDivergesAt $x₀; init_left $f $x₀ laws
      | guard_target =ₛ RightLimitInfty $f $x₀; init_right $f $x₀ laws
      | guard_target =ₛ ($f).rightDivergesAt $x₀; init_right $f $x₀ laws
      first
      | implement_infty h laws
      | implement_diverg h laws
  )
  | _ => Lean.Macro.throwError "unexpected syntax"

open Classical PolyCalc in section
variable {x₀ L : ℝ} {f : RFunction}

/-
lemma SeqLimit.toExpr
  : SeqLimit a L → limₙ a = the L
:= deriving_bridge₁

lemma SeqLimit.fromExpr
  : limₙ a = the L → SeqLimit a L
:= deriving_bridge₂

lemma SeqLimitPosInfty.toExpr
  : SeqLimitPosInfty a → limₙ a = +∞
:= deriving_bridge₁

lemma SeqLimitPosInfty.fromExpr
  : limₙ a = +∞ → SeqLimitPosInfty a
:= deriving_bridge₂

lemma SeqLimitNegInfty.toExpr
  : SeqLimitNegInfty a → limₙ a = -∞
:= deriving_bridge₁

lemma SeqLimitNegInfty.fromExpr
  : limₙ a = -∞ → SeqLimitNegInfty a
:= deriving_bridge₂

lemma SeqLimitInfty.toExpr
  : SeqLimitInfty a → limₙ a =. ∞
:= deriving_bridge₁ a

lemma SeqLimitInfty.fromExpr
  : limₙ a =. ∞ → SeqLimitInfty a
:= deriving_bridge₂ a

lemma SeqLimitDiverg.toExpr
  : a.diverges → limₙ a =. diverg
:= deriving_bridge₁ a

lemma SeqLimitDiverg.fromExpr
  : limₙ a =. diverg → a.diverges
:= deriving_bridge₂ a
-/

lemma FuncLimit.toExpr
  : FuncLimit f x₀ L → lim x₀ f = the L
:= deriving_bridge₁

lemma FuncLimit.fromExpr
  : lim x₀ f = the L → FuncLimit f x₀ L
:= deriving_bridge₂

lemma FuncLimitPosInfty.toExpr
  : FuncLimitPosInfty f x₀ → lim x₀ f = +∞
:= deriving_bridge₁

lemma FuncLimitPosInfty.fromExpr
  : lim x₀ f = +∞ → FuncLimitPosInfty f x₀
:= deriving_bridge₂

lemma FuncLimitNegInfty.toExpr
  : FuncLimitNegInfty f x₀ → lim x₀ f = -∞
:= deriving_bridge₁

lemma FuncLimitNegInfty.fromExpr
  : lim x₀ f = -∞ → FuncLimitNegInfty f x₀
:= deriving_bridge₂

lemma FuncLimitInfty.toExpr
  : FuncLimitInfty f x₀ → lim x₀ f =. ∞
:= deriving_bridge₁ f x₀

lemma FuncLimitInfty.fromExpr
  : lim x₀ f =. ∞ → FuncLimitInfty f x₀
:= deriving_bridge₂ f x₀

lemma FuncLimitDiverg.toExpr
  : f.divergesAt x₀ → lim x₀ f =. diverg
:= deriving_bridge₁ f x₀

lemma FuncLimitDiverg.fromExpr
  : lim x₀ f =. diverg → f.divergesAt x₀
:= deriving_bridge₂ f x₀

lemma LeftLimit.toExpr
  : LeftLimit f x₀ L → lim₋ x₀ f = the L
:= deriving_bridge₁

lemma LeftLimit.fromExpr
  : lim₋ x₀ f = the L → LeftLimit f x₀ L
:= deriving_bridge₂

lemma LeftLimitPosInfty.toExpr
  : LeftLimitPosInfty f x₀ → lim₋ x₀ f = +∞
:= deriving_bridge₁

lemma LeftLimitPosInfty.fromExpr
  : lim₋ x₀ f = +∞ → LeftLimitPosInfty f x₀
:= deriving_bridge₂

lemma LeftLimitNegInfty.toExpr
  : LeftLimitNegInfty f x₀ → lim₋ x₀ f = -∞
:= deriving_bridge₁

lemma LeftLimitNegInfty.fromExpr
  : lim₋ x₀ f = -∞ → LeftLimitNegInfty f x₀
:= deriving_bridge₂

lemma LeftLimitInfty.toExpr
  : LeftLimitInfty f x₀ → lim₋ x₀ f =. ∞
:= deriving_bridge₁ f x₀

lemma LeftLimitInfty.fromExpr
  : lim₋ x₀ f =. ∞ → LeftLimitInfty f x₀
:= deriving_bridge₂ f x₀

lemma LeftLimitDiverg.toExpr
  : f.leftDivergesAt x₀ → lim₋ x₀ f =. diverg
:= deriving_bridge₁ f x₀

lemma LeftLimitDiverg.fromExpr
  : lim₋ x₀ f =. diverg → f.leftDivergesAt x₀
:= deriving_bridge₂ f x₀

lemma RightLimit.toExpr
  : RightLimit f x₀ L → lim₊ x₀ f = the L
:= deriving_bridge₁

lemma RightLimit.fromExpr
  : lim₊ x₀ f = the L → RightLimit f x₀ L
:= deriving_bridge₂

lemma RightLimitPosInfty.toExpr
  : RightLimitPosInfty f x₀ → lim₊ x₀ f = +∞
:= deriving_bridge₁

lemma RightLimitPosInfty.fromExpr
  : lim₊ x₀ f = +∞ → RightLimitPosInfty f x₀
:= deriving_bridge₂

lemma RightLimitNegInfty.toExpr
  : RightLimitNegInfty f x₀ → lim₊ x₀ f = -∞
:= deriving_bridge₁

lemma RightLimitNegInfty.fromExpr
  : lim₊ x₀ f = -∞ → RightLimitNegInfty f x₀
:= deriving_bridge₂

lemma RightLimitInfty.toExpr
  : RightLimitInfty f x₀ → lim₊ x₀ f =. ∞
:= deriving_bridge₁ f x₀

lemma RightLimitInfty.fromExpr
  : lim₊ x₀ f =. ∞ → RightLimitInfty f x₀
:= deriving_bridge₂ f x₀

lemma RightLimitDiverg.toExpr
  : f.rightDivergesAt x₀ → lim₊ x₀ f =. diverg
:= deriving_bridge₁ f x₀

lemma RightLimitDiverg.fromExpr
  : lim₊ x₀ f =. diverg → f.rightDivergesAt x₀
:= deriving_bridge₂ f x₀

lemma PosInftyLimit.toExpr
  : PosInftyLimit f L → lim +∞ f = the L
:= deriving_bridge₁

lemma PosInftyLimit.fromExpr
  : lim +∞ f = the L → PosInftyLimit f L
:= deriving_bridge₂

lemma PosInftyLimitPosInfty.toExpr
  : PosInftyLimitPosInfty f → lim +∞ f = +∞
:= deriving_bridge₁

lemma PosInftyLimitPosInfty.fromExpr
  : lim +∞ f = +∞ → PosInftyLimitPosInfty f
:= deriving_bridge₂

lemma PosInftyLimitNegInfty.toExpr
  : PosInftyLimitNegInfty f → lim +∞ f = -∞
:= deriving_bridge₁

lemma PosInftyLimitNegInfty.fromExpr
  : lim +∞ f = -∞ → PosInftyLimitNegInfty f
:= deriving_bridge₂

lemma PosInftyLimitInfty.toExpr
  : PosInftyLimitInfty f → lim +∞ f =. ∞
:= deriving_bridge₁ f

lemma PosInftyLimitInfty.fromExpr
  : lim +∞ f =. ∞ → PosInftyLimitInfty f
:= deriving_bridge₂ f

lemma PosInftyLimitDiverg.toExpr
  : f.divergesAtPosInfty → lim +∞ f =. diverg
:= deriving_bridge₁ f

lemma PosInftyLimitDiverg.fromExpr
  : lim +∞ f =. diverg → f.divergesAtPosInfty
:= deriving_bridge₂ f

lemma NegInftyLimit.toExpr
  : NegInftyLimit f L → lim -∞ f = the L
:= deriving_bridge₁

lemma NegInftyLimit.fromExpr
  : lim -∞ f = the L → NegInftyLimit f L
:= deriving_bridge₂

lemma NegInftyLimitPosInfty.toExpr
  : NegInftyLimitPosInfty f → lim -∞ f = +∞
:= deriving_bridge₁

lemma NegInftyLimitPosInfty.fromExpr
  : lim -∞ f = +∞ → NegInftyLimitPosInfty f
:= deriving_bridge₂

lemma NegInftyLimitNegInfty.toExpr
  : NegInftyLimitNegInfty f → lim -∞ f = -∞
:= deriving_bridge₁

lemma NegInftyLimitNegInfty.fromExpr
  : lim -∞ f = -∞ → NegInftyLimitNegInfty f
:= deriving_bridge₂

lemma NegInftyLimitInfty.toExpr
  : NegInftyLimitInfty f → lim -∞ f =. ∞
:= deriving_bridge₁ f

lemma NegInftyLimitInfty.fromExpr
  : lim -∞ f =. ∞ → NegInftyLimitInfty f
:= deriving_bridge₂ f

lemma NegInftyLimitDiverg.toExpr
  : f.divergesAtNegInfty → lim -∞ f =. diverg
:= deriving_bridge₁ f

lemma NegInftyLimitDiverg.fromExpr
  : lim -∞ f =. diverg → f.divergesAtNegInfty
:= deriving_bridge₂ f

lemma InftyLimit.toExpr
  : InftyLimit f L → lim ∞ f = the L
:= deriving_bridge₁

lemma InftyLimit.fromExpr
  : lim ∞ f = the L → InftyLimit f L
:= deriving_bridge₂

lemma InftyLimitPosInfty.toExpr
  : InftyLimitPosInfty f → lim ∞ f = +∞
:= deriving_bridge₁

lemma InftyLimitPosInfty.fromExpr
  : lim ∞ f = +∞ → InftyLimitPosInfty f
:= deriving_bridge₂

lemma InftyLimitNegInfty.toExpr
  : InftyLimitNegInfty f → lim ∞ f = -∞
:= deriving_bridge₁

lemma InftyLimitNegInfty.fromExpr
  : lim ∞ f = -∞ → InftyLimitNegInfty f
:= deriving_bridge₂

lemma InftyLimitInfty.toExpr
  : InftyLimitInfty f → lim ∞ f =. ∞
:= deriving_bridge₁ f

lemma InftyLimitInfty.fromExpr
  : lim ∞ f =. ∞ → InftyLimitInfty f
:= deriving_bridge₂ f

lemma InftyLimitDiverg.toExpr
  : f.divergesAtInfty → lim ∞ f =. diverg
:= deriving_bridge₁ f

lemma InftyLimitDiverg.fromExpr
  : lim ∞ f =. diverg → f.divergesAtInfty
:= deriving_bridge₂ f

macro_rules
| `(tactic| use_expr) => `(tactic|
    with_reducible first  -- avoid unintended matches
    | refine SeqLimit.fromExpr ?expr
    | refine SeqLimitPosInfty.fromExpr ?expr
    | refine SeqLimitNegInfty.fromExpr ?expr
    | refine SeqLimitInfty.fromExpr ?expr
    | refine SeqLimitDiverg.fromExpr ?expr
    | refine FuncLimit.fromExpr ?expr
    | refine FuncLimitPosInfty.fromExpr ?expr
    | refine FuncLimitNegInfty.fromExpr ?expr
    | refine FuncLimitInfty.fromExpr ?expr
    | refine FuncLimitDiverg.fromExpr ?expr
    | refine LeftLimit.fromExpr ?expr
    | refine LeftLimitPosInfty.fromExpr ?expr
    | refine LeftLimitNegInfty.fromExpr ?expr
    | refine LeftLimitInfty.fromExpr ?expr
    | refine LeftLimitDiverg.fromExpr ?expr
    | refine RightLimit.fromExpr ?expr
    | refine RightLimitPosInfty.fromExpr ?expr
    | refine RightLimitNegInfty.fromExpr ?expr
    | refine RightLimitInfty.fromExpr ?expr
    | refine RightLimitDiverg.fromExpr ?expr
    | refine PosInftyLimit.fromExpr ?expr
    | refine PosInftyLimitPosInfty.fromExpr ?expr
    | refine PosInftyLimitNegInfty.fromExpr ?expr
    | refine PosInftyLimitInfty.fromExpr ?expr
    | refine PosInftyLimitDiverg.fromExpr ?expr
    | refine NegInftyLimit.fromExpr ?expr
    | refine NegInftyLimitPosInfty.fromExpr ?expr
    | refine NegInftyLimitNegInfty.fromExpr ?expr
    | refine NegInftyLimitInfty.fromExpr ?expr
    | refine NegInftyLimitDiverg.fromExpr ?expr
    | refine InftyLimit.fromExpr ?expr
    | refine InftyLimitPosInfty.fromExpr ?expr
    | refine InftyLimitNegInfty.fromExpr ?expr
    | refine InftyLimitInfty.fromExpr ?expr
    | refine InftyLimitDiverg.fromExpr ?expr
)

end
