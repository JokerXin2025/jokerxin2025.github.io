/-
    «Calculus_21».Limit.Tactics.Equiv
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal
import «Calculus_21».Limit.Tactics.Congr
import «Calculus_21».Limit.Tactics.Cont


namespace Calculus_21

section
variable (f : RFunction) (f' : outParam (RFunction)) (x₀ : ℝ) (cond : outParam Prop)

class AutoEquiv where
  equiv : cond → lim x₀ (f / f') = the 1

class AutoLeftEquiv where
  equiv : cond → lim₋ x₀ (f / f') = the 1

class AutoRightEquiv where
  equiv : cond → lim₊ x₀ (f / f') = the 1

end

section
variable {f f' g g' : RFunction} {x₀ L : ℝ} {c₁ c₂ : Prop}

instance equiv_mul [h_f : AutoEquiv f f' x₀ c₁] [h_g : AutoEquiv g g' x₀ c₂]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g' x) x₀ (c₁ ∧ c₂)
:= sorry

instance equiv_mul' [h_f : AutoEquiv f f' x₀ c₁]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g x) x₀ c₁
:= sorry

instance equiv_mul'' [h_g : AutoEquiv g g' x₀ c₂]
  : AutoEquiv (fun x ↦ f x * g x) (fun x ↦ f x * g' x) x₀ c₂
:= sorry

instance leftequiv_mul [h_f : AutoLeftEquiv f f' x₀ c₁] [h_g : AutoLeftEquiv g g' x₀ c₂]
  : AutoLeftEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g' x) x₀ (c₁ ∧ c₂)
:= sorry

instance leftequiv_mul' [h_f : AutoLeftEquiv f f' x₀ c₁]
  : AutoLeftEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g x) x₀ c₁
:= sorry

instance leftequiv_mul'' [h_g : AutoLeftEquiv g g' x₀ c₂]
  : AutoLeftEquiv (fun x ↦ f x * g x) (fun x ↦ f x * g' x) x₀ c₂
:= sorry

instance rightequiv_mul [h_f : AutoRightEquiv f f' x₀ c₁] [h_g : AutoRightEquiv g g' x₀ c₂]
  : AutoRightEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g' x) x₀ (c₁ ∧ c₂)
:= sorry

instance rightequiv_mul' [h_f : AutoRightEquiv f f' x₀ c₁]
  : AutoRightEquiv (fun x ↦ f x * g x) (fun x ↦ f' x * g x) x₀ c₁
:= sorry

instance rightequiv_mul'' [h_g : AutoRightEquiv g g' x₀ c₂]
  : AutoRightEquiv (fun x ↦ f x * g x) (fun x ↦ f x * g' x) x₀ c₂
:= sorry

instance equiv_SqrtEquiv
  : AutoEquiv (rfun x ↦ Real'.sqrt (1 + x) - 1) (rfun x ↦ x / 2) 0 True
:= sorry

instance equiv_SqrtEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.sqrt (1 + f x) - 1) (fun x ↦ f x / 2) x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_SqrtEquiv
  : AutoLeftEquiv (rfun x ↦ Real'.sqrt (1 + x) - 1) (rfun x ↦ x / 2) 0 True
:= sorry

instance leftequiv_SqrtEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.sqrt (1 + f x) - 1) (fun x ↦ f x / 2) x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_SqrtEquiv
  : AutoRightEquiv (rfun x ↦ Real'.sqrt (1 + x) - 1) (rfun x ↦ x / 2) 0 True
:= sorry

instance rightequiv_SqrtEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.sqrt (1 + f x) - 1) (fun x ↦ f x / 2) x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_PowerEquiv {a : ℝ}
  : AutoEquiv (rfun x ↦ (1 + x) ^ (a : ℝ') - 1) (rfun x ↦ ↑a * x) 0 (a ≠ 0)
:= sorry

instance equiv_PowerEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ (1 + f x) ^ (a : ℝ') - 1) (fun x ↦ a * f x) x₀ (c₁ ∧ L = 0 ∧ a ≠ 0)
:= sorry

instance leftequiv_PowerEquiv {a : ℝ}
  : AutoLeftEquiv (rfun x ↦ (1 + x) ^ (a : ℝ') - 1) (rfun x ↦ a * x) 0 (a ≠ 0)
:= sorry

instance leftequiv_PowerEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ (1 + f x) ^ (a : ℝ') - 1) (fun x ↦ a * f x) x₀ (c₁ ∧ L = 0 ∧ a ≠ 0)
:= sorry

instance rightequiv_PowerEquiv {a : ℝ}
  : AutoRightEquiv (rfun x ↦ (1 + x) ^ (a : ℝ') - 1) (rfun x ↦ a * x) 0 (a ≠ 0)
:= sorry

instance rightequiv_PowerEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ (1 + f x) ^ (a : ℝ') - 1) (fun x ↦ a * f x) x₀ (c₁ ∧ L = 0 ∧ a ≠ 0)
:= sorry

instance equiv_ExpEquiv
  : AutoEquiv (rfun x ↦ exp1 ^ x - 1) (·) 0 True
:= sorry

instance equiv_ExpEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ exp1 ^ (f x) - 1) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_ExpEquiv
  : AutoLeftEquiv (rfun x ↦ exp1 ^ x - 1) (·) 0 True
:= sorry

instance leftequiv_ExpEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ exp1 ^ (f x) - 1) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_ExpEquiv
  : AutoRightEquiv (rfun x ↦ exp1 ^ x - 1) (·) 0 True
:= sorry

instance rightequiv_ExpEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ exp1 ^ (f x) - 1) f x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_ExpowEquiv {a : ℝ}
  : AutoEquiv (rfun x ↦ a ^ x - 1) (· * Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance equiv_ExpowEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ a ^ f x - 1) (fun x ↦ f x * Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance leftequiv_ExpowEquiv {a : ℝ}
  : AutoLeftEquiv (rfun x ↦ a ^ x - 1) (· * Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance leftequiv_ExpowEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ a ^ f x - 1) (fun x ↦ f x * Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance rightequiv_ExpowEquiv {a : ℝ}
  : AutoRightEquiv (rfun x ↦ a ^ x - 1) (· * Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance rightequiv_ExpowEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ a ^ f x - 1) (fun x ↦ f x * Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance equiv_LnEquiv
  : AutoEquiv (fun x ↦ Real'.log (1 + x)) (·) 0 True
:= sorry

instance equiv_LnEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.log (1 + f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_LnEquiv
  : AutoLeftEquiv (fun x ↦ Real'.log (1 + x)) (·) 0 True
:= sorry

instance leftequiv_LnEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.log (1 + f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_LnEquiv
  : AutoRightEquiv (fun x ↦ Real'.log (1 + x)) (·) 0 True
:= sorry

instance rightequiv_LnEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.log (1 + f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_LogEquiv {a : ℝ}
  : AutoEquiv (fun x ↦ Real'.logb a (1 + x)) (· / Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance equiv_LogEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.logb a (1 + f x))
    (fun x ↦ f x / Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance leftequiv_LogEquiv {a : ℝ}
  : AutoLeftEquiv (fun x ↦ Real'.logb a (1 + x)) (· / Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance leftequiv_LogEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.logb a (1 + f x))
    (fun x ↦ f x / Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance rightequiv_LogEquiv {a : ℝ}
  : AutoRightEquiv (fun x ↦ Real'.logb a (1 + x)) (· / Real.log a) 0 (a > 0 ∧ a ≠ 1)
:= sorry

instance rightequiv_LogEquiv' {f : RFunction} {a x₀ L : ℝ} {c₁ : Prop}
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.logb a (1 + f x))
    (fun x ↦ f x / Real.log a) x₀ (c₁ ∧ L = 0 ∧ a > 0 ∧ a ≠ 1)
:= sorry

instance equiv_SinEquiv
  : AutoEquiv Sin (·) 0 True
:= sorry

instance equiv_SinEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.sin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_SinEquiv
  : AutoLeftEquiv Sin (·) 0 True
:= sorry

instance leftequiv_SinEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.sin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_SinEquiv
  : AutoRightEquiv Sin (·) 0 True
:= sorry

instance rightequiv_SinEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.sin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_TanEquiv
  : AutoEquiv Tan (·) 0 True
:= sorry

instance equiv_TanEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.tan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_TanEquiv
  : AutoLeftEquiv Tan (·) 0 True
:= sorry

instance leftequiv_TanEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.tan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_TanEquiv
  : AutoRightEquiv Tan (·) 0 True
:= sorry

instance rightequiv_TanEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.tan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_ArcsinEquiv
  : AutoEquiv Arcsin (·) 0 True
:= sorry

instance equiv_ArcsinEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.arcsin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_ArcsinEquiv
  : AutoLeftEquiv Arcsin (·) 0 True
:= sorry

instance leftequiv_ArcsinEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.arcsin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_ArcsinEquiv
  : AutoRightEquiv Arcsin (·) 0 True
:= sorry

instance rightequiv_ArcsinEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.arcsin (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance equiv_ArctanEquiv
  : AutoEquiv Arctan (·) 0 True
:= sorry

instance equiv_ArctanEquiv'
    [h_ifs : AutoFuncLimit f x₀ c₁ L]
  : AutoEquiv (fun x ↦ Real'.arctan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance leftequiv_ArctanEquiv
  : AutoLeftEquiv Arctan (·) 0 True
:= sorry

instance leftequiv_ArctanEquiv'
    [h_ifs : AutoLeftLimit f x₀ c₁ L]
  : AutoLeftEquiv (fun x ↦ Real'.arctan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

instance rightequiv_ArctanEquiv
  : AutoRightEquiv Arctan (·) 0 True
:= sorry

instance rightequiv_ArctanEquiv'
    [h_ifs : AutoRightLimit f x₀ c₁ L]
  : AutoRightEquiv (fun x ↦ Real'.arctan (f x)) f x₀ (c₁ ∧ L = 0)
:= sorry

end

lemma autoEquiv {f f' g : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoEquiv f f' x₀ cond] (h_cond : cond)
  : (lim x₀ fun x ↦ f x / g x) = lim x₀ fun x ↦ f' x / g x
:= sorry

lemma autoEquiv' {f g g' : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoEquiv g g' x₀ cond] (h_cond : cond)
  : (lim x₀ fun x ↦ f x / g x) = lim x₀ fun x ↦ f x / g' x
:= sorry

lemma autoLeftEquiv {f f' g : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoLeftEquiv f f' x₀ cond] (h_cond : cond)
  : (lim₋ x₀ fun x ↦ f x / g x) = lim₋ x₀ fun x ↦ f' x / g x
:= sorry

lemma autoLeftEquiv' {f g g' : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoLeftEquiv g g' x₀ cond] (h_cond : cond)
  : (lim₋ x₀ fun x ↦ f x / g x) = lim₋ x₀ fun x ↦ f x / g' x
:= sorry

lemma autoRightEquiv {f f' g : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoRightEquiv f f' x₀ cond] (h_cond : cond)
  : (lim₊ x₀ fun x ↦ f x / g x) = lim₊ x₀ fun x ↦ f' x / g x
:= sorry

lemma autoRightEquiv' {f g g' : RFunction} {x₀ : ℝ} {cond : Prop}
    [AutoRightEquiv g g' x₀ cond] (h_cond : cond)
  : (lim₊ x₀ fun x ↦ f x / g x) = lim₊ x₀ fun x ↦ f x / g' x
:= sorry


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
  simp (discharger := auto_side_condition) only [
    autoEquiv,
    autoEquiv',
    autoLeftEquiv,
    autoLeftEquiv',
    autoRightEquiv,
    autoRightEquiv'
  ]
  try lim_congr 1; auto_solver
)

end Calculus_21


section
open Calculus_21

/-
example
  : lim 0 (rfun x ↦ Real'.sin x / x) = lim 0 (rfun x ↦ x / x)
:= by lim_equiv
example
  : lim π (fun x ↦ (Real.log (1 + (x - π)) * Real.arcsin (x - π)) / (Real.sin (x - π) * Real.cos x))
      = lim π fun x ↦ ((x - π) * (x - π)) / ((x - π) * Real.cos x)
:= by sorry -- lim_equiv
example
  : lim 0 (fun x ↦ (Real.arctan (Real.exp x - 1) * Real.sin (Real.tan x))
        / (Real.sin x * Real.arcsin (x ^ 2) * (Real.exp (Real.arcsin x) - 1)))
      = lim 0 (rfun x ↦ 1 / x ^ 2)
:= by sorry -- lim_equiv
-/

end
