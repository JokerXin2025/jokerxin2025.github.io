/-
    «Calculus_21».Integral.Tactics.Table
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.PrimitiveExpr.Init
import «Calculus_21».Derivative.Tactics.Calc
import «Calculus_21».Function.Tactics.CountableZeros


class AutoPrimitive (f : ℝ → ℝ)
    (f' : outParam (ℝ → ℝ)) (cond : outParam Prop) where
  eq : cond → ∫ f' =. prim f

section

variable {C k a : ℝ} {f g f' g' : ℝ → ℝ} {c₁ c₂ : Prop}
-- Integral exceptions are counted on all of `ℝ`, including points where a
-- partially defined expression's natural domain would exclude its zeros.
local notation "CZ" => (fun f : ℝ → ℝ => RFunction.CountableZeros (total f))

private instance primitive_patch₁
  : AutoPrimitive (k + ·) (fun _ ↦ 1) True
:= sorry

private instance primitive_patch₁'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((k + ·) ∘ f) (fun x ↦ f' x) c₁
:= sorry

private instance primitive_patch₂
  : AutoPrimitive (k - ·) (fun _ ↦ -1) True
:= sorry

private instance primitive_patch₂'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((k - ·) ∘ f) (fun x ↦ - f' x) c₁
:= sorry

private instance primitive_patch₃
  : AutoPrimitive (k * ·) (fun _ ↦ k) True
:= sorry

private instance primitive_patch₃'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((k * ·) ∘ f) (fun x ↦ k * f' x) c₁
:= sorry

private instance primitive_patch₄
  : AutoPrimitive (k / ·) (fun x ↦ -k / x ^ 2) True
:= sorry

private instance primitive_patch₄'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((k / ·) ∘ f) (fun x ↦ -k * f' x / f x ^ 2) (c₁ ∧ CZ f)
:= sorry

private instance primitive_patch₅
  : AutoPrimitive (-·) (fun _ ↦ -1) True
:= sorry

private instance primitive_patch₅'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((-·) ∘ f) (fun x ↦ - f' x) c₁
:= sorry

private instance primitive_patch₆
  : AutoPrimitive (·⁻¹) (fun x ↦ -1 / x ^ 2) True
:= sorry

private instance primitive_patch₆'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((·⁻¹) ∘ f) (fun x ↦ - f' x / f x ^ 2) (c₁ ∧ CZ f)
:= sorry

private instance primitive_Constant
  : AutoPrimitive (const C) (fun _ ↦ 0) True
:= sorry

private instance primitive_Constant'
  : AutoPrimitive (fun _ ↦ C) (fun _ ↦ 0) True
:= primitive_Constant

private instance primitive_Identity
  : AutoPrimitive id (fun _ ↦ 1) True
:= sorry

private instance primitive_Identity'
  : AutoPrimitive (·) (fun _ ↦ 1) True
:= primitive_Identity

private instance primitive_SMul
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (k • f) (fun x ↦ k * f' x) c₁
:= sorry

private instance primitive_Add
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (f + g) (fun x ↦ f' x + g' x) (c₁ ∧ c₂)
:= sorry

private instance primitive_Add'
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (fun x ↦ f x + g x) (fun x ↦ f' x + g' x) (c₁ ∧ c₂)
:= primitive_Add

private instance primitive_Neg
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (-f) (fun x ↦ - f' x) c₁
:= sorry

private instance primitive_Neg'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ - f x) (fun x ↦ - f' x) c₁
:= primitive_Neg

private instance primitive_Sub
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (f - g) (fun x ↦ f' x - g' x) (c₁ ∧ c₂)
:= sorry

private instance primitive_Sub'
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (fun x ↦ f x - g x) (fun x ↦ f' x - g' x) (c₁ ∧ c₂)
:= primitive_Sub

private instance primitive_Mul
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (f * g) (fun x ↦ f' x * g x + f x * g' x) (c₁ ∧ c₂)
:= sorry

private instance primitive_Mul'
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (fun x ↦ f x * g x) (fun x ↦ f' x * g x + f x * g' x) (c₁ ∧ c₂)
:= primitive_Mul

private instance primitive_Inv
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive f⁻¹ (fun x ↦ - f' x / f x ^ 2) (c₁ ∧ CZ f)
:= sorry

private instance primitive_Inv'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ (f x)⁻¹) (fun x ↦ - f' x / f x ^ 2) (c₁ ∧ CZ f)
:= primitive_Inv

private instance primitive_Div
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (f / g) (fun x ↦ (f' x * g x - f x * g' x) / g x ^ 2)
      (c₁ ∧ c₂ ∧ CZ g)
:= sorry

private instance primitive_Div'
    [h_f : AutoPrimitive f f' c₁] [h_g : AutoPrimitive g g' c₂]
  : AutoPrimitive (fun x ↦ f x / g x) (fun x ↦ (f' x * g x - f x * g' x) / g x ^ 2)
      (c₁ ∧ c₂ ∧ CZ g)
:= primitive_Div

private instance primitive_Abs
  : AutoPrimitive abs (fun x ↦ x / |x|) True
:= sorry

private instance primitive_Sqrt
  : AutoPrimitive sqrt (fun x ↦ 1 / (2 * √x)) True
:= sorry

private instance primitive_Power
  : AutoPrimitive (pow a) (fun x ↦ a * x ^ (a - 1)) True
:= sorry

private instance primitive_Power_ℤ {n : ℤ}
  : AutoPrimitive (npow n) (fun x ↦ n * x ^ (n - 1)) True
:= sorry

private instance primitive_Power_ℕ {n : ℕ}
  : AutoPrimitive (npow n) (fun x ↦ (n : ℝ) * x ^ ((n : ℤ) - 1)) True
:= sorry

private instance primitive_Exp
  : AutoPrimitive exp (fun x ↦ exp x) True
:= sorry

private instance primitive_Expow
  : AutoPrimitive (a ^ ·) (fun x ↦ ln a * a ^ x) (a > 0)
:= sorry

private instance primitive_Ln
  : AutoPrimitive ln (fun x ↦ x⁻¹) True
:= sorry

private instance primitive_Log
  : AutoPrimitive (log a) (fun x ↦ (ln a * x)⁻¹) (a > 0 ∧ a ≠ 1)
:= sorry

private instance primitive_Sin
  : AutoPrimitive sin (fun x ↦ cos x) True
:= sorry

private instance primitive_Cos
  : AutoPrimitive cos (fun x ↦ - sin x) True
:= sorry

private instance primitive_Tan
  : AutoPrimitive tan (fun x ↦ sec x ^ 2) True
:= sorry

private instance primitive_Cot
  : AutoPrimitive cot (fun x ↦ - csc x ^ 2) True
:= sorry

private instance primitive_Sec
  : AutoPrimitive sec (fun x ↦ tan x * sec x) True
:= sorry

private instance primitive_Csc
  : AutoPrimitive csc (fun x ↦ - cot x * csc x) True
:= sorry

private instance primitive_Sinh
  : AutoPrimitive sinh (fun x ↦ cosh x) True
:= sorry

private instance primitive_Cosh
  : AutoPrimitive cosh (fun x ↦ sinh x) True
:= sorry

private instance primitive_Tanh
  : AutoPrimitive tanh (fun x ↦ sech x ^ 2) True
:= sorry

private instance primitive_Coth
  : AutoPrimitive coth (fun x ↦ - csch x ^ 2) True
:= sorry

private instance primitive_Sech
  : AutoPrimitive sech (fun x ↦ - tanh x * sech x) True
:= sorry

private instance primitive_Csch
  : AutoPrimitive csch (fun x ↦ - coth x * csch x) True
:= sorry

private instance primitive_Arcsin
  : AutoPrimitive arcsin (fun x ↦ 1 / √(1 - x ^ 2)) True
:= sorry

private instance primitive_Arccos
  : AutoPrimitive arccos (fun x ↦ -1 / √(1 - x ^ 2)) True
:= sorry

private instance primitive_Arctan
  : AutoPrimitive arctan (fun x ↦ (1 + x ^ 2)⁻¹) True
:= sorry

private instance primitive_Arccot
  : AutoPrimitive arccot (fun x ↦ -1 / (1 + x ^ 2)) True
:= sorry

private instance primitive_Arcsec
  : AutoPrimitive arcsec (fun x ↦ 1 / (|x| * √(x ^ 2 - 1))) True
:= sorry

private instance primitive_Arccsc
  : AutoPrimitive arccsc (fun x ↦ -1 / (|x| * √(x ^ 2 - 1))) True
:= sorry

private instance primitive_compAbs
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (abs ∘ f) (fun x ↦ f x / |f x| * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compAbs'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ |f x|) (fun x ↦ f x / |f x| * f' x) (c₁ ∧ CZ f)
:= primitive_compAbs

private instance primitive_compSqrt
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (sqrt ∘ f) (fun x ↦ 1 / (2 * √(f x)) * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compSqrt'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ √(f x)) (fun x ↦ 1 / (2 * √(f x)) * f' x) (c₁ ∧ CZ f)
:= primitive_compSqrt

private instance primitive_compPower
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((· ^ a) ∘ f) (fun x ↦ a * f x ^ (a - 1) * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compPower'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ f x ^ a) (fun x ↦ a * f x ^ (a - 1) * f' x) (c₁ ∧ CZ f)
:= primitive_compPower

private instance primitive_compPower_ℤ {n : ℤ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((· ^ n) ∘ f) (fun x ↦ n * f x ^ (n - 1) * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compPower_ℤ' {n : ℤ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ f x ^ n) (fun x ↦ n * f x ^ (n - 1) * f' x) (c₁ ∧ CZ f)
:= primitive_compPower_ℤ

private instance primitive_compPower_ℕ {n : ℕ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((· ^ n) ∘ f) (fun x ↦ n * f x ^ (n - 1) * f' x) c₁
:= sorry

private instance primitive_compPower_ℕ' {n : ℕ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ f x ^ n) (fun x ↦ n * f x ^ (n - 1) * f' x) c₁
:= primitive_compPower_ℕ

private instance primitive_compExp
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (exp ∘ f) (fun x ↦ exp (f x) * f' x) c₁
:= sorry

private instance primitive_compExp'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ exp (f x)) (fun x ↦ exp (f x) * f' x) c₁
:= primitive_compExp

private instance primitive_compExpow
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((a ^ ·) ∘ f) (fun x ↦ ln a * a ^ f x * f' x) (c₁ ∧ a > 0)
:= sorry

private instance primitive_compExpow'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ a ^ f x) (fun x ↦ ln a * a ^ f x * f' x) (c₁ ∧ a > 0)
:= primitive_compExpow

private instance primitive_compLn
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (ln ∘ f) (fun x ↦ (f x)⁻¹ * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compLn'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ ln (f x)) (fun x ↦ (f x)⁻¹ * f' x) (c₁ ∧ CZ f)
:= primitive_compLn

private instance primitive_compLnAbs
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((ln |·|) ∘ f) (fun x ↦ (f x)⁻¹ * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compLnAbs'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ ln |f x|) (fun x ↦ (f x)⁻¹ * f' x) (c₁ ∧ CZ f)
:= primitive_compLnAbs

private instance primitive_compLog
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (log a ∘ f) (fun x ↦ (ln a * f x)⁻¹ * f' x)
      (c₁ ∧ a > 0 ∧ a ≠ 1 ∧ CZ f)
:= sorry

private instance primitive_compLog'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ log a (f x)) (fun x ↦ (ln a * f x)⁻¹ * f' x)
      (c₁ ∧ a > 0 ∧ a ≠ 1 ∧ CZ f)
:= primitive_compLog

private instance primitive_compLogAbs
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive ((log a |·|) ∘ f) (fun x ↦ (ln a * f x)⁻¹ * f' x)
      (c₁ ∧ a > 0 ∧ a ≠ 1 ∧ CZ f)
:= sorry

private instance primitive_compLogAbs'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ log a |f x|) (fun x ↦ (ln a * f x)⁻¹ * f' x)
      (c₁ ∧ a > 0 ∧ a ≠ 1 ∧ CZ f)
:= primitive_compLogAbs

private instance primitive_compSin
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (sin ∘ f) (fun x ↦ cos (f x) * f' x) c₁
:= sorry

private instance primitive_compSin'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ sin (f x)) (fun x ↦ cos (f x) * f' x) c₁
:= primitive_compSin

private instance primitive_compCos
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (cos ∘ f) (fun x ↦ -sin (f x) * f' x) c₁
:= sorry

private instance primitive_compCos'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ cos (f x)) (fun x ↦ -sin (f x) * f' x) c₁
:= primitive_compCos

private instance primitive_compTan
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (tan ∘ f) (fun x ↦ sec (f x) ^ 2 * f' x) (c₁ ∧ CZ (cos ∘ f))
:= sorry

private instance primitive_compTan'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ tan (f x)) (fun x ↦ sec (f x) ^ 2 * f' x)
      (c₁ ∧ CZ (cos ∘ f))
:= primitive_compTan

private instance primitive_compCot
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (cot ∘ f) (fun x ↦ -csc (f x) ^ 2 * f' x) (c₁ ∧ CZ (sin ∘ f))
:= sorry

private instance primitive_compCot'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ cot (f x)) (fun x ↦ -csc (f x) ^ 2 * f' x)
      (c₁ ∧ CZ (sin ∘ f))
:= primitive_compCot

private instance primitive_compSec
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (sec ∘ f) (fun x ↦ tan (f x) * sec (f x) * f' x)
      (c₁ ∧ CZ (cos ∘ f))
:= sorry

private instance primitive_compSec'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ sec (f x)) (fun x ↦ tan (f x) * sec (f x) * f' x)
      (c₁ ∧ CZ (cos ∘ f))
:= primitive_compSec

private instance primitive_compCsc
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (csc ∘ f) (fun x ↦ -cot (f x) * csc (f x) * f' x)
      (c₁ ∧ CZ (sin ∘ f))
:= sorry

private instance primitive_compCsc'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ csc (f x)) (fun x ↦ -cot (f x) * csc (f x) * f' x)
      (c₁ ∧ CZ (sin ∘ f))
:= primitive_compCsc

private instance primitive_compSinh
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (sinh ∘ f) (fun x ↦ cosh (f x) * f' x) c₁
:= sorry

private instance primitive_compSinh'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ sinh (f x)) (fun x ↦ cosh (f x) * f' x) c₁
:= primitive_compSinh

private instance primitive_compCosh
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (cosh ∘ f) (fun x ↦ sinh (f x) * f' x) c₁
:= sorry

private instance primitive_compCosh'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ cosh (f x)) (fun x ↦ sinh (f x) * f' x) c₁
:= primitive_compCosh

private instance primitive_compTanh
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (tanh ∘ f) (fun x ↦ sech (f x) ^ 2 * f' x) c₁
:= sorry

private instance primitive_compTanh'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ tanh (f x)) (fun x ↦ sech (f x) ^ 2 * f' x) c₁
:= primitive_compTanh

private instance primitive_compCoth
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (coth ∘ f) (fun x ↦ -csch (f x) ^ 2 * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compCoth'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ coth (f x)) (fun x ↦ -csch (f x) ^ 2 * f' x) (c₁ ∧ CZ f)
:= primitive_compCoth

private instance primitive_compSech
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (sech ∘ f) (fun x ↦ -tanh (f x) * sech (f x) * f' x) c₁
:= sorry

private instance primitive_compSech'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ sech (f x)) (fun x ↦ -tanh (f x) * sech (f x) * f' x) c₁
:= primitive_compSech

private instance primitive_compCsch
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (csch ∘ f) (fun x ↦ -coth (f x) * csch (f x) * f' x) (c₁ ∧ CZ f)
:= sorry

private instance primitive_compCsch'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ csch (f x)) (fun x ↦ -coth (f x) * csch (f x) * f' x)
      (c₁ ∧ CZ f)
:= primitive_compCsch

private instance primitive_compArcsin
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arcsin ∘ f) (fun x ↦ 1 / √(1 - f x ^ 2) * f' x)
      (c₁ ∧ {x | f x = -1 ∨ f x = 1}.Countable)
:= sorry

private instance primitive_compArcsin'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arcsin (f x)) (fun x ↦ 1 / √(1 - f x ^ 2) * f' x)
      (c₁ ∧ {x | f x = -1 ∨ f x = 1}.Countable)
:= primitive_compArcsin

private instance primitive_compArccos
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arccos ∘ f) (fun x ↦ -1 / √(1 - f x ^ 2) * f' x)
      (c₁ ∧ {x | f x = -1 ∨ f x = 1}.Countable)
:= sorry

private instance primitive_compArccos'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arccos (f x)) (fun x ↦ -1 / √(1 - f x ^ 2) * f' x)
      (c₁ ∧ {x | f x = -1 ∨ f x = 1}.Countable)
:= primitive_compArccos

private instance primitive_compArctan
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arctan ∘ f) (fun x ↦ (1 + f x ^ 2)⁻¹ * f' x) c₁
:= sorry

private instance primitive_compArctan'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arctan (f x)) (fun x ↦ (1 + f x ^ 2)⁻¹ * f' x) c₁
:= primitive_compArctan

private instance primitive_compArccot
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arccot ∘ f) (fun x ↦ -1 / (1 + f x ^ 2) * f' x) c₁
:= sorry

private instance primitive_compArccot'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arccot (f x)) (fun x ↦ -1 / (1 + f x ^ 2) * f' x) c₁
:= primitive_compArccot

private instance primitive_compArcsec
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arcsec ∘ f) (fun x ↦ 1 / (|f x| * √(f x ^ 2 - 1)) * f' x)
      (c₁ ∧ {x | f x = 0 ∨ f x = -1 ∨ f x = 1}.Countable)
:= sorry

private instance primitive_compArcsec'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arcsec (f x))
      (fun x ↦ 1 / (|f x| * √(f x ^ 2 - 1)) * f' x)
      (c₁ ∧ {x | f x = 0 ∨ f x = -1 ∨ f x = 1}.Countable)
:= primitive_compArcsec

private instance primitive_compArccsc
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (arccsc ∘ f) (fun x ↦ -1 / (|f x| * √(f x ^ 2 - 1)) * f' x)
      (c₁ ∧ {x | f x = 0 ∨ f x = -1 ∨ f x = 1}.Countable)
:= sorry

private instance primitive_compArccsc'
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (fun x ↦ arccsc (f x))
      (fun x ↦ -1 / (|f x| * √(f x ^ 2 - 1)) * f' x)
      (c₁ ∧ {x | f x = 0 ∨ f x = -1 ∨ f x = 1}.Countable)
:= primitive_compArccsc

private instance primitive_compPower_named
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (pow a ∘ f) (fun x ↦ a * f x ^ (a - 1) * f' x) (c₁ ∧ CZ f)
:= primitive_compPower

private instance primitive_compPower_named_ℤ {n : ℤ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (npow n ∘ f) (fun x ↦ n * f x ^ (n - 1) * f' x) (c₁ ∧ CZ f)
:= primitive_compPower_ℤ

private instance primitive_compPower_named_ℕ {n : ℕ}
    [h_f : AutoPrimitive f f' c₁]
  : AutoPrimitive (npow n ∘ f) (fun x ↦ (n : ℝ) * f x ^ ((n : ℤ) - 1) * f' x)
      (c₁ ∧ CZ f)
:= primitive_compPower_ℤ

end

lemma autoPrimitive {f' g' f : ℝ → ℝ} {cond : Prop}
    [AutoPrimitive f f' cond]
    (h_eq : ∃ s : Set ℝ, s.Countable ∧ ∀ x ∉ s, f' x = g' x) (h_cond : cond)
  : ∫ g' =. prim f
:= by
  obtain ⟨s, hs, hfg⟩ := h_eq
  exact PrimitiveExpr.CongrOutside hs (fun x hx => (hfg x hx).symm) (AutoPrimitive.eq h_cond)


macro "int_table" : tactic => `(tactic|
  focus
    intros
    apply autoPrimitive
    case' h_eq =>
      refine ⟨∅, Set.countable_empty, ?_⟩
      try
        intro x _
        push_cast
        auto_solver
    case' h_cond =>
      repeat any_goals apply And.intro
      all_goals try trivial
      all_goals try countable_zeros
)

macro "int_table" "except" excepts:term : tactic => `(tactic|
  focus
    intros
    apply autoPrimitive
    case' h_eq =>
      refine ⟨$excepts, ?countability, ?equal⟩
      case' countability =>
        first
        | apply Set.countable_empty
        | apply Set.countable_singleton
        | skip
      case' equal =>
        intro x hx
        try have hx' : x ≠ _ := by simpa only [Set.mem_singleton_iff] using hx
        push_cast
        auto_solver
    case' h_cond =>
      repeat any_goals apply And.intro
      all_goals try trivial
      all_goals try countable_zeros
)
