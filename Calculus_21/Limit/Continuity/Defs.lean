/-
    «Calculus_21».Limit.Continuity.Defs
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Defs


#page title { Continuity }

namespace Calculus_21

namespace RFunction
variable (f : RFunction) (x₀ : ℝ)

/-- RFunction `f` is continuous at `x₀`. -/
def isContinuousAt : Prop :=
  lim x₀ (.rfun f .var) = f x₀

/-- RFunction `f` is continuous (on its domain). -/
def isContinuous : Prop :=
  ∀ x ∈ f.domain, f.isContinuousAt x

/-- RFunction `f` is left-continuous at `x₀`. -/
def isLeftContinuousAt : Prop :=
  lim x₀⁻ (.rfun f .var) = f x₀

/-- RFunction `f` is right-continuous at `x₀`. -/
def isRightContinuousAt : Prop :=
  lim x₀⁺ (.rfun f .var) = f x₀

/-- RFunction `f` is continuous on the interval `Ioo l r`. -/
def isContinuousOnIoo (l r : ℝ) : Prop :=
  ∀ x ∈ Ioo l r, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Iio r`. -/
def isContinuousOnIio (r : ℝ) : Prop :=
  ∀ x ∈ Iio r, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Ioi l`. -/
def isContinuousOnIoi (l : ℝ) : Prop :=
  ∀ x ∈ Ioi l, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Iii`. -/
def isContinuousOnIii : Prop :=
  ∀ x ∈ Iii, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Ico l r`, where continuity at the
endpoint here refers to right-continuity. -/
def isContinuousOnIco (l r : ℝ) : Prop :=
  f.isRightContinuousAt l
  ∧ ∀ x ∈ Ioo l r, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Ioc l r`, where continuity at the
endpoint here refers to left-continuity. -/
def isContinuousOnIoc (l r : ℝ) : Prop :=
  f.isLeftContinuousAt r
  ∧ ∀ x ∈ Ioo l r, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Ici l`, where continuity at the
endpoint here refers to right-continuity. -/
def isContinuousOnIci (l : ℝ) : Prop :=
  f.isRightContinuousAt l
  ∧ ∀ x ∈ Ioi l, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Iic r`, where continuity at the
endpoint here refers to left-continuity. -/
def isContinuousOnIic (r : ℝ) : Prop :=
  f.isLeftContinuousAt r
  ∧ ∀ x ∈ Iio r, f.isContinuousAt x

/-- RFunction `f` is continuous on the interval `Icc l r`, where continuity at the
endpoints here refers to right-continuity and left-continuity respectively. -/
def isContinuousOnIcc (l r : ℝ) : Prop :=
  f.isRightContinuousAt l
  ∧ f.isLeftContinuousAt r
  ∧ ∀ x ∈ Ioo l r, f.isContinuousAt x

end RFunction

/-
#page theorem lim_comp_sv {f g : RFunction} {𝕒 : LimitPosition} {u₀ : ℝ}
    (h_cont : f.isContinuousAt u₀)
  : lim 𝕒 g = the u₀ → lim 𝕒 (fun x ↦ ⇧f (g x)) = f u₀
:= sorry
-/

namespace RFunction.isContinuousAt
variable {f g : RFunction} {x₀ : ℝ}

#page theorem add
  : f.isContinuousAt x₀ → g.isContinuousAt x₀
    → isContinuousAt (fun x ↦ f x + g x) x₀
:= sorry

#page theorem sub
  : f.isContinuousAt x₀ → g.isContinuousAt x₀
    → isContinuousAt (fun x ↦ f x - g x) x₀
:= sorry

#page theorem mul
  : f.isContinuousAt x₀ → g.isContinuousAt x₀
    → isContinuousAt (fun x ↦ f x * g x) x₀
:= sorry

#page theorem div
  : f.isContinuousAt x₀ → g.isContinuousAt x₀
    → isContinuousAt (fun x ↦ f x / g x) x₀
:= sorry

#page theorem pow
  : f.isContinuousAt x₀ → g.isContinuousAt x₀
    → isContinuousAt (fun x ↦ f x ^ g x) x₀
:= sorry

#page theorem comp {u₀ : ℝ}
    (h_u₀ : g x₀ = u₀)
  : g.isContinuousAt x₀ → f.isContinuousAt u₀
    → isContinuousAt (fun x ↦ ⇧f (g x)) x₀
:= sorry

end RFunction.isContinuousAt

lemma autoContinuousLimit {f : RFunction} {𝕒 : LimitPosition}
    {cond : Prop} {val : ℝ} [AutoContinuousLimit f 𝕒 cond val]
  : cond → lim 𝕒 (.rfun f .var) = the val
:= AutoContinuousLimit.eq


syntax "auto_limit_side_condition" : tactic
macro_rules
| `(tactic| auto_limit_side_condition) => `(tactic|
  try solve
  | auto_side_condition
  | (simp only [RFunction.comp,
      mem_Ioo, mem_Icc, mem_Ioc, mem_Ico, mem_Iio, mem_Iic,
      mem_Ioi, mem_Ici, mem_Iii, mem_setOf_eq] <;> auto_side_condition)
  | (constructor <;> auto_limit_side_condition)
)

/-- **Limit Calculator (Based on Continuity)**

    __Usage__ `lim_cont`

    - Rewrites supported finite limits at real points in the goal, including
      - `FuncLimitExpr` (`lim x f`)
      - `LeftLimitExpr` (`lim₋ x f`)
      - `RightLimitExpr` (`lim₊ x f`)

    - `lim_cont` uses the registered `AutoFuncLimit`, `AutoLeftLimit` and
      `AutoRightLimit` instances for arithmetic operations, elementary functions
      and their compositions, then attempts to simplify and solve remaining goals.

    - Side conditions from the instances are combined by conjunction. The
      following are sufficient conditions used by the current instances:

      - `lim x f ≠ 0` for `lim x f⁻¹`
      - `lim x g ≠ 0` for `lim x (f / g)`
      - `x > 0` for `lim x sqrt` and `lim₋ x sqrt`
      - `x ≥ 0` for `lim₊ x sqrt`
      - `x > 0` for `lim x (pow a)` and `lim₋ x (pow a)`
      - `x > 0 ∨ (a ≥ 0 ∧ x = 0)` for `lim₊ x (pow a)`
      - `n ≥ 0 ∨ x ≠ 0` for `lim x (npow n)`, where `n : ℤ`
      - `n > 0 ∨ x ≠ 0` for `lim x (npow n)`, where `n : ℕ`
      - `a > 0` for `lim x (a ^ ·)`
      - `x > 0` for `lim x ln`
      - `x > 0 ∧ a > 0 ∧ a ≠ 1` for `lim x (log a)`
      - `cos x ≠ 0` for `lim x tan`
      - `sin x ≠ 0` for `lim x cot`
      - `cos x ≠ 0` for `lim x sec`
      - `sin x ≠ 0` for `lim x csc`
      - `x ≠ 0` for `lim x coth`
      - `x ≠ 0` for `lim x csch`
      - `x > -1 ∧ x < 1` for `lim x arcsin`
      - `x > -1 ∧ x ≤ 1` for `lim₋ x arcsin`
      - `x ≥ -1 ∧ x < 1` for `lim₊ x arcsin`
      - `x > -1 ∧ x < 1` for `lim x arccos`
      - `x > -1 ∧ x ≤ 1` for `lim₋ x arccos`
      - `x ≥ -1 ∧ x < 1` for `lim₊ x arccos`
      - `x < -1 ∨ x > 1` for `lim x arcsec`
      - `x ≤ -1 ∨ x > 1` for `lim₋ x arcsec`
      - `x < -1 ∨ x ≥ 1` for `lim₊ x arcsec`
      - `x < -1 ∨ x > 1` for `lim x arccsc`
      - `x ≤ -1 ∨ x > 1` for `lim₋ x arccsc`
      - `x < -1 ∨ x ≥ 1` for `lim₊ x arccsc`

    - Side conditions will be discharged by:
      - `trivial`
      - `tauto`
      - `positivity`
      - `norm_num`
      - `nlinarith`

    - Finally, `lim_cont` tries to close the goal with some built-in tactics.

    __Examples__
    ```lean
    variable {x : ℝ}
    example
      : lim 1 (fun t ↦ ln t / t) = the 0
    := by lim_cont
    example
      : lim x (fun t ↦ exp (sin t + cos t)) = the (exp (sin x + cos x))
    := by lim_cont
    example (_ : x ≠ 0)
      : lim x (fun t ↦ t⁻¹ + t) = the ((x ^ 2 + 1) / x)
    := by lim_cont
    example
      : lim₊ 0 sqrt = the 0
    := by lim_cont
    example
      : lim₋ 1 arcsin = the (arcsin 1)
    := by lim_cont
    ```
-/
macro "lim_cont" : tactic => `(tactic| focus
  intros
  try elementary_simp
  simp (discharger := auto_limit_side_condition) only [autoContinuousLimit]
  try expr_simp
  try auto_solver
)

script_macro «lim_cont» "lim_cont" => `(tactic| lim_cont)
script_info «lim_cont» {
  templates := [{
    lang := zh, tag := "连续性",
    content := ""
  }, {
    lang := en, tag := "cont",
    content := ""
  }]
}

end Calculus_21
