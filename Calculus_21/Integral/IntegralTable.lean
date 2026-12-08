/-
    «Calculus_21».Integral.IntegralTable
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Integral.Tactics.Table


namespace IntegralTable
variable {a C : ℝ}

theorem Constant
  : ∫ (const C) =. prim fun x ↦ C * x
:= by int_table

theorem Identity
  : ∫ id =. prim fun x ↦ x ^ 2 / 2
:= by int_table

theorem Power_ℕ {n : ℕ}
  : ∫ (fun x ↦ x ^ n) =. prim fun x ↦ x ^ (n + 1) / (n + 1)
:= by int_table

theorem Exp
  : ∫ exp =. prim exp
:= by int_table

theorem Ln
  : ∫ (fun x ↦ ln x) =. prim fun x ↦ x * ln x - x
:= by int_table except {0}

theorem Log (ha : a > 0) (ha₁ : a ≠ 1)
  : ∫ (log a) =. prim fun x ↦ (x * ln |x| - x) / ln a
:= by int_table except {0}; rw [Real.log_abs]; grind

theorem Sin
  : ∫ sin =. prim (-cos)
:= by int_table

theorem Cos
  : ∫ cos =. prim sin
:= by int_table

theorem Sinh
  : ∫ sinh =. prim cosh
:= by int_table

theorem Cosh
  : ∫ cosh =. prim sinh
:= by int_table

theorem toConstant
  : ∫ (fun _x ↦ 0) =. prim (const C)
:= by int_table

theorem toIdentity
  : ∫ (fun _x ↦ 1) =. prim id
:= by int_table

theorem toExp
  : ∫ (fun x ↦ exp x) =. prim exp
:= by int_table

theorem toSin
  : ∫ (fun x ↦ cos x) =. prim sin
:= by int_table

theorem toCos
  : ∫ (fun x ↦ - sin x) =. prim cos
:= by int_table

theorem toArctan
  : ∫ (fun x ↦ (1 + x ^ 2)⁻¹) =. prim arctan
:= by int_table

theorem Reciprocal
  : ∫ (fun x ↦ x⁻¹) =. prim (ln |·|)
:= by int_table

theorem ReciprocalLogSquare
  : ∫ (fun x ↦ x⁻¹) =. prim fun x ↦ ln (x ^ 2) / 2
:= by int_table

theorem IntPow (m : ℤ) (hm : m ≠ -1)
  : ∫ (fun x ↦ x ^ m) =. prim fun x ↦ x ^ (m + 1) / (m + 1)
:= by int_table

theorem InverseSquare
  : ∫ (fun x ↦ 1 / x ^ 2) =. prim (-·⁻¹)
:= by int_table

theorem toTanh
  : ∫ (fun x ↦ sech x ^ 2) =. prim tanh
:= by int_table

theorem toCoth
  : ∫ (fun x ↦ - csch x ^ 2) =. prim coth
:= by int_table

theorem toSech
  : ∫ (fun x ↦ - tanh x * sech x) =. prim sech
:= by int_table

theorem toCsch
  : ∫ (fun x ↦ - coth x * csch x) =. prim csch
:= by int_table

theorem Arctan
  : ∫ (fun x ↦ arctan x) =. prim fun x ↦ x * arctan x - ln (1 + x ^ 2) / 2
:= by int_table

theorem Arccot
  : ∫ (fun x ↦ arccot x) =. prim fun x ↦ x * arccot x + ln (1 + x ^ 2) / 2
:= by int_table

theorem toArccot
  : ∫ (fun x ↦ -1 / (1 + x ^ 2)) =. prim arccot
:= by int_table

theorem Abs
  : ∫ (fun x ↦ |x|) =. prim fun x ↦ x * |x| / 2
:= by int_table except {0}

theorem toAbs
  : ∫ (fun x ↦ x / |x|) =. prim abs
:= by int_table

theorem ReciprocalQuadratic {a : ℝ} (ha : a > 0)
  : ∫ (fun x ↦ 1 / (a ^ 2 + x ^ 2)) =. prim fun x ↦ arctan (x / a) / a
:= by int_table

theorem SinSquare
  : ∫ (fun x ↦ sin x ^ 2) =. prim fun x ↦ (x - sin x * cos x) / 2
:= by int_table; rename_i x _; grind [Real.sin_sq_add_cos_sq x]

theorem CosSquare
  : ∫ (fun x ↦ cos x ^ 2) =. prim fun x ↦ (x + sin x * cos x) / 2
:= by int_table; rename_i x _; grind [Real.sin_sq_add_cos_sq x]

theorem Tanh
  : ∫ (fun x ↦ tanh x) =. prim fun x ↦ ln (cosh x)
:= by int_table; rw [Real.tanh_eq_sinh_div_cosh]; field_simp

theorem Coth
  : ∫ (fun x ↦ coth x) =. prim fun x ↦ ln |sinh x|
:= by int_table; rw [Real.tanh_eq_sinh_div_cosh]; grind

theorem SechSquare
  : ∫ (fun x ↦ sech x ^ 2) =. prim tanh
:= by int_table

theorem CschSquare
  : ∫ (fun x ↦ csch x ^ 2) =. prim (-coth)
:= by int_table

theorem Sech
  : ∫ (fun x ↦ sech x) =. prim fun x ↦ arctan (sinh x)
:= by int_table; rw [Real.cosh_sq']

theorem Csch
  : ∫ (fun x ↦ csch x) =. prim fun x ↦ ln |tanh (x / 2)|
:= by
  int_table
  rw [Real.tanh_eq_sinh_div_cosh]
  rename_i x _
  have heq : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
    convert Real.sinh_two_mul (x / 2) using 1
    congr 1
    ring
  rw [heq]
  grind

end IntegralTable
