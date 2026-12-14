/-
    «Calculus_21».Limit.Infinitesimal
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs


#page title { Infinitesimal }

namespace Calculus_21

namespace RFunction
variable (f : RFunction) (𝕒 : LimitPosition)

/-- RFunction `f` is an infinitesimal at `𝕒`. -/
def isInfinitesimalAt : Prop :=
  lim 𝕒 (f x) = the 0

decl_info RFunction.isInfinitesimalAt {
  names := [ zh => "无穷小" ; en => "infinitesimal" ],
  templates := [
    "lam.ifs" | zh => template% { body(0,1) "是无穷小" }
    "lam.ifs" | en => template% { body(0,1) "is an infinitesimal" }
    "ifs" | zh => template% { arg(0) "是无穷小" }
    "ifs" | en => template% { arg(0) "is an infinitesimal" }
    "lam.ifs-at" | zh =>
      template% { body(0,1) "是" $ binder(0,1) r"\to " arg(1) $ "时的无穷小" }
    "lam.ifs-at" | en =>
      template% { body(0,1) "is an infinitesimal when" $ binder(0,1) r"\to "
                  arg(1) $ }
    "ifs-at" | zh => template% { arg(0) "是" arg(1) "处的无穷小" }
    "ifs-at" | en => template% { arg(0) "is an infinitesimal at" arg(1) } ] }

end RFunction

namespace RFunction.isInfinitesimalAt
variable {f : RFunction}

lemma «o1» {𝕒 : LimitPosition} {C : ℝ}
  : f.isInfinitesimalAt 𝕒 → (asym[𝕒] x ↦ f x) =. (asym[𝕒] x ↦ o(C))
:= sorry

lemma left {x₀ : ℝ}
  : f.isInfinitesimalAt x₀ → f.isInfinitesimalAt x₀⁻
:= sorry

lemma right {x₀ : ℝ}
  : f.isInfinitesimalAt x₀ → f.isInfinitesimalAt x₀⁺
:= sorry

end RFunction.isInfinitesimalAt

lemma isInfinitesimalAt_of_o1 {f : RFunction} {𝕒 : LimitPosition} {C : ℝ}
  : (asym[𝕒] x ↦ f x) =. (asym[𝕒] x ↦ o(C)) → f.isInfinitesimalAt 𝕒
:= sorry


#page sub title { Properties }

namespace RFunction
variable {f g : RFunction}

#page theorem isInfinitesimalAt.mulBounded {x₀ : ℝ}
    (h_ifs : f.isInfinitesimalAt x₀)
    (h_bound : g.isBounded)
    (h_g_dom : ∃ δ > 0, Nbhd x₀ δ ⊆ g.domain)
  : isInfinitesimalAt (fun x ↦ f x * g x) x₀
:= sorry

#page theorem isInfinitesimalAt.mulLocalBounded {x₀ : ℝ}
    (h_ifs : f.isInfinitesimalAt x₀)
    (h_bound : g.isLocallyBounded x₀)
    (h_g_dom : ∃ δ > 0, Nbhd x₀ δ ⊆ g.domain)
  : isInfinitesimalAt (fun x ↦ f x * g x) x₀
:= sorry

-- TODO: add variants of above theorems for other limits here

#page theorem isInfinitesimalAt.add {𝕒 : LimitPosition}
  : f.isInfinitesimalAt 𝕒 → g.isInfinitesimalAt 𝕒
    → isInfinitesimalAt (fun x ↦ f x + g x) 𝕒
:= sorry

#page theorem isInfinitesimalAt.mul {𝕒 : LimitPosition}
  : f.isInfinitesimalAt 𝕒 → g.isInfinitesimalAt 𝕒
    → isInfinitesimalAt (fun x ↦ f x * g x) 𝕒
:= sorry

end RFunction


#page sub title { Higher-Order Infinitesimal }

namespace RFunction
variable (f g : RFunction) (𝕒 : LimitPosition)

/-- RFunction `f` is a higher-order infinitesimal of `g` at `𝕒`. -/
def isHigherInfinitesimalOf : Prop :=
  f.isInfinitesimalAt 𝕒 ∧ g.isInfinitesimalAt 𝕒
  ∧ lim 𝕒 (f x / g x) = the 0

decl_info isHigherInfinitesimalOf {
  names := [ zh => "高阶无穷小" ; en => "higher-order infinitesimal" ],
  templates := [
    "lam.higher-ifs" | zh =>
      template% { body(0,1) "是" body(1,1) "的高阶无穷小" }
    "lam.higher-ifs" | en =>
      template% { body(0,1) "is a higher-order infinitesimal of" body(1,1) }
    "higher-ifs" | zh =>
      template% { arg(0) "是" arg(1) "的高阶无穷小" }
    "higher-ifs" | en =>
      template% { arg(0) "is a higher-order infinitesimal of" arg(1) }
    "lam.higher-ifs-at" | zh =>
      template% { body(0,1) "是" body(1,1) "在" $ binder(1,1) r"\to " arg(2) $
      "时的高阶无穷小" }
    "lam.higher-ifs-at" | en =>
      template% { body(0,1) "is a higher-order infinitesimal of" body(1,1) "when"
                  $ binder(1,1) r"\to " arg(2) $ }
    "higher-ifs-at" | zh =>
      template% { arg(0) "是" arg(1) "在" arg(2) "处的高阶无穷小" }
    "higher-ifs-at" | en =>
      template% { arg(0) "is a higher-order infinitesimal of" arg(1) "at"
                  arg(2) } ] }

end RFunction

namespace RFunction.isHigherInfinitesimalOf
variable {f g : RFunction}

lemma o {𝕒 : LimitPosition}
  : f.isHigherInfinitesimalOf g 𝕒 → (asym[𝕒] x ↦ f x) =. (asym[𝕒] x ↦ o(g x))
:= sorry

lemma left {x₀ : ℝ}
  : f.isHigherInfinitesimalOf g x₀ → f.isHigherInfinitesimalOf g x₀⁻
:= sorry

lemma right {x₀ : ℝ}
  : f.isHigherInfinitesimalOf g x₀ → f.isHigherInfinitesimalOf g x₀⁺
:= sorry

end RFunction.isHigherInfinitesimalOf

lemma isHigherInfinitesimalOf_of_o {f g : RFunction} {𝕒 : LimitPosition}
  : (asym[𝕒] x ↦ f x) =. (asym[𝕒] x ↦ o(g x)) → f.isHigherInfinitesimalOf g 𝕒
:= sorry

/-
lemma intro_add_o {f g : RFunction} {𝕒 : LimitPosition}
    (h_ifs : ∃ h : RFunction,
      λx.f = (fun x ↦ g x + h x) ∧ h.isHigherInfinitesimalOf g 𝕒)
  : princ λx.f =. λx.g + o(λx.g)
:= sorry
-/


#page sub title { Equivalent Infinitesimal }

namespace RFunction
variable (f g : RFunction) (𝕒 : LimitPosition)

/-- RFunction `f` is an equivalent infinitesimal of `g` at `𝕒`. -/
def isEquivInfinitesimalOf : Prop :=
  f.isInfinitesimalAt 𝕒 ∧ g.isInfinitesimalAt 𝕒
  ∧ lim 𝕒 (f x / g x) = the 1

decl_info isEquivInfinitesimalOf {
  names := [ zh => "等价无穷小" ; en => "equivalent infinitesimal" ],
  templates := [
    "lam.equiv-ifs" | zh =>
      template% { body(0,1) "是" body(1,1) "的等价无穷小" }
    "lam.equiv-ifs" | en =>
      template% { body(0,1) "is an equivalent infinitesimal of" body(1,1) }
    "equiv-ifs" | zh =>
      template% { arg(0) "是" arg(1) "的等价无穷小" }
    "equiv-ifs" | en =>
      template% { arg(0) "is an equivalent infinitesimal of" arg(1) }
    "lam.equiv-ifs-at" | zh =>
      template% { body(0,1) "是" body(1,1) "在" $ binder(1,1) r"\to " arg(2) $
      "时的等价无穷小" }
    "lam.equiv-ifs-at" | en =>
      template% { body(0,1) "is an equivalent infinitesimal of" body(1,1) "when"
                  $ binder(1,1) r"\to " arg(2) $ }
    "equiv-ifs-at" | zh =>
      template% { arg(0) "是" arg(1) "在" arg(2) "处的等价无穷小" }
    "equiv-ifs-at" | en =>
      template% { arg(0) "is an equivalent infinitesimal of" arg(1) "at"
                  arg(2) } ] }

end RFunction

namespace RFunction.isEquivInfinitesimalOf
variable {f g : RFunction}

lemma diff_o {𝕒 : LimitPosition}
  : f.isEquivInfinitesimalOf g 𝕒 → (asym[𝕒] x ↦ f x - g x) =. (asym[𝕒] x ↦ o(f x))
:= sorry

lemma diff_o' {𝕒 : LimitPosition}
  : f.isEquivInfinitesimalOf g 𝕒 → (asym[𝕒] x ↦ f x - g x) =. (asym[𝕒] x ↦ o(g x))
:= sorry

lemma left {x₀ : ℝ}
  : f.isEquivInfinitesimalOf g x₀ → f.isEquivInfinitesimalOf g x₀⁻
:= sorry

lemma right {x₀ : ℝ}
  : f.isEquivInfinitesimalOf g x₀ → f.isEquivInfinitesimalOf g x₀⁺
:= sorry

end RFunction.isEquivInfinitesimalOf

lemma isEquivInfinitesimalOf_of_diff_o {f g : RFunction} {𝕒 : LimitPosition}
  : (asym[𝕒] x ↦ f x - g x) =. (asym[𝕒] x ↦ o(f x)) → f.isEquivInfinitesimalOf g 𝕒
:= sorry

lemma isEquivInfinitesimalOf_of_diff_o' {f g : RFunction} {𝕒 : LimitPosition}
  : (asym[𝕒] x ↦ f x - g x) =. (asym[𝕒] x ↦ o(g x)) → f.isEquivInfinitesimalOf g 𝕒
:= sorry


#page sub sub title { Substitution Rules }

namespace FuncLimitExprRule
variable {𝕒 : LimitPosition}

/-
#page theorem equiv_subst {f f' : RFunction} (g : RFunction)
    (h_equiv : lim 𝕒 (fun x ↦ f x / f' x) = the 1)
  : lim 𝕒 (fun x ↦ f x * g x) = lim 𝕒 (fun x ↦ f' x * g x)
:= sorry

#page theorem equiv_subst' {g g' : RFunction} (f h : RFunction)
    (h_equiv : lim 𝕒 (fun x ↦ g x / g' x) = the 1)
  : lim 𝕒 (fun x ↦ f x / (g x * h x)) = lim 𝕒 (fun x ↦ f x / (g' x * h x))
:= sorry
-/

end FuncLimitExprRule


#page sub sub title { Basic Equivalent Infinitesimals }

namespace FuncLimitExprRule
variable {f : RFunction} {𝕒 : LimitPosition}

/-
#page theorem exp_equiv
  : lim 0 (fun x ↦ (↑'exp1 ^ ↑'x - 1) / ↑'x) = the 1
:= sorry

theorem exp_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ (↑'exp1 ^ (f x) - 1) / f x) = the 1
:= sorry

#page theorem log_equiv
  : lim 0 (fun x ↦ Real'.log (1 + ↑'x) / ↑'x) = the 1
:= sorry

theorem log_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.log (1 + f x) / f x) = the 1
:= sorry

#page theorem expb_equiv {a : ℝ}
    (h_a : a > 0 ∧ a ≠ 1)
  : lim 0 (fun x ↦ (↑'a ^ ↑'x - 1) / (↑'x * Real'.log ↑'a)) = the 1
:= sorry

theorem expb_equiv' {a : ℝ}
    (h_a : a > 0 ∧ a ≠ 1)
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ (↑'a ^ f x - 1) / (f x * Real'.log ↑'a)) = the 1
:= sorry

#page theorem logb_equiv {a : ℝ}
    (h_a : a > 0 ∧ a ≠ 1)
  : lim 0 (fun x ↦ Real'.logb ↑'a (1 + ↑'x) / (↑'x / Real'.log ↑'a)) = the 1
:= sorry

theorem logb_equiv' {a : ℝ}
    (h_a : a > 0 ∧ a ≠ 1)
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.logb ↑'a (1 + f x) / (f x / Real'.log ↑'a)) = the 1
:= sorry

#page theorem sin_equiv
  : lim 0 (fun x ↦ Real'.sin ↑'x / ↑'x) = the 1
:= sorry

theorem sin_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.sin (f x) / f x) = the 1
:= sorry

#page theorem tan_equiv
  : lim 0 (fun x ↦ Real'.tan ↑'x / ↑'x) = the 1
:= sorry

theorem tan_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.tan (f x) / f x) = the 1
:= sorry

#page theorem arcsin_equiv
  : lim 0 (fun x ↦ Real'.arcsin ↑'x / ↑'x) = the 1
:= sorry

theorem arcsin_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.arcsin (f x) / f x) = the 1
:= sorry

#page theorem arctan_equiv
  : lim 0 (fun x ↦ Real'.arctan ↑'x / ↑'x) = the 1
:= sorry

theorem arctan_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ Real'.arctan (f x) / f x) = the 1
:= sorry

#page theorem sqrt_equiv
  : lim 0 (fun x ↦ (Real'.sqrt (1 + ↑'x) - 1) / (↑'x / 2)) = the 1
:= sorry

theorem sqrt_equiv'
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ (Real'.sqrt (1 + f x) - 1) / (f x / 2)) = the 1
:= sorry

#page theorem power_equiv {a : ℝ}
    (h_a : a ≠ 0)
  : lim 0 (fun x ↦ ((1 + ↑'x) ^ ↑'a - 1) / (↑'a * ↑'x)) = the 1
:= sorry

theorem power_equiv' {a : ℝ}
    (h_a : a ≠ 0)
    (h_ifs : f.isInfinitesimalAt 𝕒)
  : lim 𝕒 (fun x ↦ ((1 + f x) ^ ↑'a - 1) / (↑'a * f x)) = the 1
:= sorry
-/

end FuncLimitExprRule

/-
class AutoEquiv (f : RFunction) (f' : outParam RFunction) (𝕒 : LimitPosition)
    (cond : outParam Prop) where
  equiv : cond → lim 𝕒 (fun x ↦ f x / f' x) = the 1

section
variable {f f' g g' : RFunction} {𝕒 : LimitPosition} {L : ℝ} {c₁ c₂ : Prop}

-- TODO: the following three instances need the (currently missing) local
-- nonzero-ness of the unchanged factor to be derivable; they are kept as
-- axioms, like the substitution rules above.
instance equiv_mul [h_f : AutoEquiv f f' 𝕒 c₁] [h_g : AutoEquiv g g' 𝕒 c₂]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g' x) 𝕒 (c₁ ∧ c₂)
:= sorry

instance equiv_mul' [h_f : AutoEquiv f f' 𝕒 c₁]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g x) 𝕒 c₁
:= sorry

instance equiv_mul'' [h_g : AutoEquiv g g' 𝕒 c₂]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f x * g' x) 𝕒 c₂
:= sorry

instance
  : AutoEquiv (fun x ↦ ↑'exp1 ^ ↑'x - 1) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.exp_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ ↑'exp1 ^ (f x) - 1) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.exp_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance
  : AutoEquiv (fun x ↦ Real'.log (1 + ↑'x)) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.log_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.log (1 + f x)) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.log_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance {a : ℝ}
  : AutoEquiv (fun x ↦ ↑'a ^ ↑'x - 1) (fun x ↦ ↑'x * Real'.log ↑'a) 0 (a > 0 ∧ a ≠ 1)
:= ⟨FuncLimitExprRule.expb_equiv⟩

instance {a : ℝ} [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ ↑'a ^ f x - 1) (fun x ↦ f x * Real'.log ↑'a) 𝕒 (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= ⟨fun h => FuncLimitExprRule.expb_equiv' ⟨h.2.2.1, h.2.2.2⟩ (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2.1])⟩

instance {a : ℝ}
  : AutoEquiv (fun x ↦ Real'.logb ↑'a (1 + ↑'x)) (fun x ↦ ↑'x / Real'.log ↑'a) 0 (a > 0 ∧ a ≠ 1)
:= ⟨FuncLimitExprRule.logb_equiv⟩

instance {a : ℝ} [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.logb ↑'a (1 + f x)) (fun x ↦ f x / Real'.log ↑'a) 𝕒 (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= ⟨fun h => FuncLimitExprRule.logb_equiv' ⟨h.2.2.1, h.2.2.2⟩ (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2.1])⟩

instance
  : AutoEquiv (fun x ↦ Real'.sin ↑'x) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.sin_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.sin (f x)) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.sin_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance
  : AutoEquiv (fun x ↦ Real'.tan ↑'x) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.tan_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.tan (f x)) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.tan_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance
  : AutoEquiv (fun x ↦ Real'.arcsin ↑'x) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.arcsin_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.arcsin (f x)) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.arcsin_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance
  : AutoEquiv (fun x ↦ Real'.arctan ↑'x) (·) 0 True
:= ⟨fun _ => FuncLimitExprRule.arctan_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.arctan (f x)) f 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.arctan_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance
  : AutoEquiv (fun x ↦ Real'.sqrt (1 + ↑'x) - 1) (fun x ↦ ↑'x / 2) 0 True
:= ⟨fun _ => FuncLimitExprRule.sqrt_equiv⟩

instance [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ Real'.sqrt (1 + f x) - 1) (fun x ↦ f x / 2) 𝕒 (c₁ ∧ L = 0)
:= ⟨fun h => FuncLimitExprRule.sqrt_equiv' (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2])⟩

instance {a : ℝ}
  : AutoEquiv (fun x ↦ (1 + ↑'x) ^ ↑'a - 1) (fun x ↦ ↑a * ↑'x) 0 (a ≠ 0)
:= ⟨FuncLimitExprRule.power_equiv⟩

instance {a : ℝ} [h_ifs : AutoContinuousLimit f 𝕒 c₁ L]
  : AutoEquiv (fun x ↦ (1 + f x) ^ ↑'a - 1) (fun x ↦ ↑'a * f x) 𝕒 (c₁ ∧ L = 0 ∧ a ≠ 0)
:= ⟨fun h => FuncLimitExprRule.power_equiv' h.2.2 (by
      rw [RFunction.isInfinitesimalAt, h_ifs.eq h.1, h.2.1])⟩

end

section
variable {f f' g g' : RFunction} {𝕒 : LimitPosition} {cond : Prop}

lemma autoEquiv [AutoEquiv f f' 𝕒 cond] (h_cond : cond)
  : lim 𝕒 (fun x ↦ f x / g x) = lim 𝕒 (fun x ↦ f' x / g x)
:= FuncLimitExprRule.equiv_subst _ <| AutoEquiv.equiv h_cond

namespace Real'
variable {z : ℝ'}

/-- Multiplication by one in `ℝ'`. -/
theorem mul_one_val : z * Real'.val (1 : ℝ) = z := by
  cases z
  · rw [Real'.mul_val_val]
    exact congrArg Real'.val (mul_one _)
  · rfl

end Real'

lemma autoEquiv' [AutoEquiv g g' 𝕒 cond] (h_cond : cond)
  : lim 𝕒 (fun x ↦ f x / g x) = lim 𝕒 (fun x ↦ f x / g' x)
:= by
  have h : lim 𝕒 (fun x ↦ f x / (g x * Real'.val (1 : ℝ)))
         = lim 𝕒 (fun x ↦ f x / (g' x * Real'.val (1 : ℝ))) :=
    FuncLimitExprRule.equiv_subst' f (fun _ ↦ Real'.val (1 : ℝ)) <| AutoEquiv.equiv h_cond
  simpa only [Real'.mul_one_val] using h

end
-/


/-- **Equivalent Infinitesimal Substitution**

    __Usage__ `lim_equiv`

    - Only used for limit expression, including
      - `FuncLimitExpr`
      - `LeftLimitExpr`
      - `RightLimitExpr`

    - `lim_equiv` uses these built-in equivalent infinitesimals to simplify the
      original expression:

      - `√(1 + f x) - 1 ~ f x / 2`
      - `(1 + f x) ^ a - 1 ~ a * f x` when `a ≠ 0`
      - `(1 + f x) ^ n - 1 ~ n * f x` when `n ≠ 0`
      - `exp (f x) - 1 ~ f x`
      - `a ^ f x - 1 ~ f x * ln a` when `a > 0 ∧ a ≠ 1`
      - `ln (1 + f x) ~ f x`
      - `log a (1 + f x) ~ f x / ln a` when `a > 0 ∧ a ≠ 1`
      - `sin (f x) ~ f x`
      - `tan (f x) ~ f x`
      - `arcsin (f x) ~ f x`
      - `arctan (f x) ~ f x`

      , and then uses built-in tactic `auto_eq` to solve the remaining goal.

      The `f` above refers to an infinitesimal (or just `(·)`). This is determined
      automatically by `lim_cont`.

    - Factors in the substituted expression should preferably be provided in the
      original sequence and form, in case `lim_equiv` fails to recognize it.

    - `lim_equiv` can only handle lambda functions. So do not use point-free
      operations like `f + g`, which can be replaced with `(fun x ↦ f x + g x)`.

    __Examples__
    ```lean
    example
      : (lim 0 fun x ↦ Real'.sin x / x) = lim 0 fun x ↦ x / x
    := by lim_equiv
    example
      : (lim π fun x ↦ (ln (1 + (x - π)) * arcsin (x - π)) / (sin (x - π) * cos x))
        = lim π fun x ↦ ((x - π) * (x - π)) / ((x - π) * cos x)
    := by lim_equiv
    example
      : (lim 0 fun x ↦  (arctan (exp x - 1) * sin (tan x))
                      / (sin x * arcsin (x ^ 2) * (exp (arcsin x) - 1)))
        =? lim 0 fun x ↦ 1 / x ^ 2
    := by lim_equiv
    ```
-/
macro "lim_equiv" : tactic => `(tactic| focus
  intros
  simp (discharger := auto_side_condition) only [autoEquiv, autoEquiv']
  -- try lim_congr 1; auto_solver
  try auto_solver
)

/-
example
  : (lim 0 fun x ↦ Real'.sin ↑'x / ↑'x) = lim 0 fun x ↦ ↑'x / ↑'x
:= by lim_equiv
-/

end Calculus_21
