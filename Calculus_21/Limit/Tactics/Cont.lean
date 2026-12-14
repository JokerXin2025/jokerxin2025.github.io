/-
    «Calculus_21».Limit.Tactics.Cont
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Expr.Rules
import «Calculus_21».Limit.Expr.Elementary


namespace Calculus_21

end Calculus_21

/-

section

example
  : lim 1 (rfun x ↦ Real'.log x / x) = the 0
:= by lim_cont
example (x₀ : ℝ)
  : lim x₀ (rfun x ↦ exp1 ^ (Real'.sin x + Real'.cos x)) = the (exp1 ^ (Real.sin x₀ + Real.cos x₀))
:= by lim_cont
example (x₀ : ℝ) (_ : x₀ ≠ 0)
  : lim x₀ (rfun x ↦ x⁻¹ + x) = the ((x₀ ^ 2 + 1) / x₀)
:= by lim_cont
example
  : lim₊ 0 Sqrt = the 0
:= by lim_cont
example
  : lim₋ 1 Arcsin = the (arcsin 1)
:= by lim_cont

end

/-! # 从 Test/Overall.lean 迁移的 `lim_cont` 测试 -/

section
variable {x a b C : ℝ} {n : ℤ}

-- 基本函数。

example
  : lim x (Const C) = the C
:= by lim_cont

example
  : lim x (Const 5) = the 5
:= by lim_cont

example
  : lim x Ident = the x
:= by lim_cont

example
  : lim x Ident = the x
:= by lim_cont

example
  : lim x (-ᵈIdent) = the (-x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (¹/Ident) = the x⁻¹
:= by lim_cont

example
  : lim x Abs = the |x|
:= by lim_cont

example (_ : x > 0)
  : lim x Sqrt = the √x
:= by lim_cont

example (_ : a > 0) (_ : x > 0)
  : lim x (Ident ^ᵈ Const a) = the (Power ⟨a, by grind⟩ ⟨x, by grind⟩)
:= by lim_cont

example
  : lim x Exp = the (Real.exp x)
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩) = the (a ^ x)
:= by lim_cont

example (_ : x > 0)
  : lim x Ln = the (Real.log x)
:= by lim_cont

example (h_a : a > 0 ∧ a ≠ 1) (_ : x > 0)
  : lim x (Log ⟨a, h_a⟩) = the (Real.log x / Real.log a)
:= by lim_cont

example
  : lim x Sin = the (Real.sin x)
:= by lim_cont

example
  : lim x Cos = the (Real.cos x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x Tan = the (Real.tan x)
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x Cot = the (Real.cot x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x Sec = the ((Real.cos x)⁻¹)
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x Csc = the ((Real.sin x)⁻¹)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arcsin = the (Real.arcsin x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arccos = the (Real.arccos x)
:= by lim_cont

example
  : lim x Arctan = the (Real.arctan x)
:= by lim_cont

example
  : lim x Arccot = the (π / 2 - Real.arctan x)
:= by lim_cont

example (_ : x < -1 ∨ x > 1)
  : lim x Arcsec = the (Real.arccos x⁻¹)
:= by lim_cont

example (_ : x < -1 ∨ x > 1)
  : lim x Arccsc = the (Real.arcsin x⁻¹)
:= by lim_cont

example
  : lim x Sinh = the (Real.sinh x)
:= by lim_cont

example
  : lim x Cosh = the (Real.cosh x)
:= by lim_cont

example
  : lim x Tanh = the (Real.tanh x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x Coth = the ((Real.tanh x)⁻¹)
:= by lim_cont

example
  : lim x Sech = the ((Real.cosh x)⁻¹)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x Csch = the ((Real.sinh x)⁻¹)
:= by lim_cont

-- 原 lambda 写法的独立测试。翻译后与部分基本函数用例重复，
-- 仍逐一保留，以对应原有测试。

example
  : lim x Sinh = the (Real.sinh x)
:= by lim_cont

example
  : lim x Cosh = the (Real.cosh x)
:= by lim_cont

example
  : lim x Tanh = the (Real.tanh x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arcsin = the (Real.arcsin x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x Arccos = the (Real.arccos x)
:= by lim_cont

example
  : lim x Arctan = the (Real.arctan x)
:= by lim_cont

example
  : lim x Abs = the |x|
:= by lim_cont

example (_ : x > 0)
  : lim x Sqrt = the √x
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (¹/Ident) = the (x⁻¹)
:= by lim_cont

example
  : lim x Exp = the (Real.exp x)
:= by lim_cont

example (_ : x > 0)
  : lim x Ln = the (Real.log x)
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩) = the (a ^ x)
:= by lim_cont

-- 算术运算。

example
  : lim x (Sin +ᵈ Cos) = the (Real.sin x + Real.cos x)
:= by lim_cont

example
  : lim x (Exp -ᵈ Ident) = the (Real.exp x - x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Ident *ᵈ Ln) = the (x * Real.log x)
:= by lim_cont

example (_ : x ≠ 0 ∧ Real.cos x ≠ 0)
  : lim x (Tan /ᵈ Ident) = the (Real.tan x / x)
:= by lim_cont

example
  : lim x (Ident +ᵈ Const 3) = the (x + 3)
:= by lim_cont

example
  : lim x ((2 : ℝ) •ᵈ Ident) = the (2 * x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Ident -ᵈ Sqrt) = the (x - √x)
:= by lim_cont

example
  : lim x (Exp *ᵈ Sin) = the (Real.exp x * Real.sin x)
:= by lim_cont

example
  : lim 1 (Ln /ᵈ Ident) = the 0
:= by lim_cont

example
  : lim x (Ident ^ᵈ (2 : ℕ) +ᵈ (5 : ℝ) •ᵈ Ident +ᵈ Const 6) = the (x ^ 2 + 5*x + 6)
:= by lim_cont

example (_ : x - 1 ≠ 0)
  : lim x ((Ident +ᵈ Const 1) /ᵈ (Ident -ᵈ Const 1)) = the ((x + 1) / (x - 1))
:= by lim_cont

example
  : lim x (a •ᵈ Sin +ᵈ C •ᵈ Cos) = the (a * Real.sin x + C * Real.cos x)
:= by lim_cont

example
  : lim x (Abs +ᵈ Ident) = the (|x| + x)
:= by lim_cont

example
  : lim x (Ident ^ᵈ (3 : ℕ) -ᵈ (2 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ)) +ᵈ Ident) = the (x ^ 3 - 2*x ^ 2 + x)
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x (Arcsin +ᵈ Arccos) = the (Real.arcsin x + Real.arccos x)
:= by lim_cont

example
  : lim x (Sinh +ᵈ Cosh) = the (Real.exp x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Exp +ᵈ Expow ⟨2, by norm_num⟩) = the (Real.exp x + 2 ^ x)
:= by lim_cont

example (_ : x > 0)
  : lim x (Log ⟨10, by norm_num⟩ *ᵈ Ln) = the ((Real.log x / Real.log 10) * Real.log x)
:= by lim_cont

example (_ : x ≠ 0)
  : lim x ((¹/Ident) +ᵈ Ident) = the ((x ^ 2 + 1) / x)
:= by lim_cont

example (_ : Real.cos x ≠ 0) (_ : Real.sin x ≠ 0)
  : lim x (Sec *ᵈ Csc) = the ((Real.cos x)⁻¹ * (Real.sin x)⁻¹)
:= by lim_cont

-- 复合运算。

example
  : lim x (Exp ∘ᵈ Sin) = the (Real.exp (Real.sin x))
:= by lim_cont

example (_ : Real.cos x > 0)
  : lim x (Ln ∘ᵈ Cos) = the (Real.log (Real.cos x))
:= by lim_cont

example
  : lim x (Sqrt ∘ᵈ Exp) = the (√(Real.exp x))
:= by lim_cont

example (_ : x > 0)
  : lim x (Abs ∘ᵈ Ln) = the (|Real.log x|)
:= by lim_cont

example
  : lim x (Sin ∘ᵈ Ident) = the (Real.sin x)
:= by lim_cont

example
  : lim x (Cos ∘ᵈ (Ident ^ᵈ (2 : ℕ))) = the (Real.cos (x ^ 2))
:= by lim_cont

example (_ : x > 0 ∧ Real.cos √x ≠ 0)
  : lim x (Tan ∘ᵈ Sqrt) = the (Real.tan √x)
:= by lim_cont

example (_ : Real.exp x > -1 ∧ Real.exp x < 1)
  : lim x (Arcsin ∘ᵈ Exp) = the (Real.arcsin (Real.exp x))
:= by lim_cont

example (_ : x > 0 ∧ Real.log x > -1 ∧ Real.log x < 1)
  : lim x (Arccos ∘ᵈ Ln) = the (Real.arccos (Real.log x))
:= by lim_cont

example
  : lim x (Arctan ∘ᵈ Ident) = the (Real.arctan x)
:= by lim_cont

example
  : lim x (Sinh ∘ᵈ Cosh) = the (Real.sinh (Real.cosh x))
:= by lim_cont

example (_ : x ≠ 0)
  : lim x (Log ⟨2, by norm_num⟩ ∘ᵈ Abs) = the (Real.log |x| / Real.log 2)
:= by lim_cont

example
  : lim x (Expow ⟨3, by norm_num⟩ ∘ᵈ Sin) = the (3 ^ Real.sin x)
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x ((Ident ^ᵈ (3 : ℕ)) ∘ᵈ Tan) = the (Real.tan x ^ 3)
:= by lim_cont

example
  : lim x ((Const C +ᵈ Ident) ∘ᵈ Cos) = the (C + Real.cos x)
:= by lim_cont

example
  : lim x ((-ᵈIdent) ∘ᵈ Cos) = the (-Real.cos x)
:= by lim_cont

-- 原测试没有 Real.sin x ≠ 0 的假设。表达式可以翻译，
-- 但不补充原测试缺少的条件，因此保留为可能失败的用例。

example
  : lim x ((¹/Ident) ∘ᵈ Sin) = the ((Real.sin x)⁻¹)
:= by lim_cont

example (_ : Real.cos x ≠ 0 ∧ Real.cos (Real.tan x) ≠ 0)
  : lim x (Sec ∘ᵈ Tan) = the ((Real.cos (Real.tan x))⁻¹)
:= by lim_cont

example (_ : Real.sin x ≠ 0 ∧ Real.sin (Real.cot x) ≠ 0)
  : lim x (Csc ∘ᵈ Cot) = the ((Real.sin (Real.cot x))⁻¹)
:= by lim_cont

example (_ : x > 0)
  : lim x (Sqrt ∘ᵈ Sqrt) = the (√(√x))
:= by lim_cont

example
  : lim x (Exp ∘ᵈ Exp) = the (Real.exp (Real.exp x))
:= by lim_cont

-- 多层复合与复合算术。

example
  : lim x (Exp ∘ᵈ (Sin +ᵈ Cos)) = the (Real.exp (Real.sin x + Real.cos x))
:= by lim_cont

example
  : lim x (Ln ∘ᵈ (Ident ^ᵈ (2 : ℕ) +ᵈ Const 1)) = the (Real.log (x ^ 2 + 1))
:= by lim_cont

example (_ : x > -1 ∧ x < 1)
  : lim x (Sqrt ∘ᵈ (Const 1 -ᵈ Ident ^ᵈ (2 : ℕ))) = the (√(1 - x ^ 2))
:= by lim_cont

example (_ : n > 0)
  : lim x ((Sin ^ᵈ n) *ᵈ (Cos ^ᵈ n)) = the ((Real.sin x)^n * (Real.cos x)^n)
:= by lim_cont

example
  : lim x (Ident *ᵈ (Exp ∘ᵈ (-ᵈIdent))) = the (x * Real.exp (-x))
:= by lim_cont

example (_ : Real.sin x ≠ 0)
  : lim x (Log ⟨2, by norm_num⟩ ∘ᵈ (Abs ∘ᵈ Sin)) = the (Real.log (|Real.sin x|) / Real.log 2)
:= by lim_cont

example
  : lim x ((Ident +ᵈ Const a) ^ᵈ (5 : ℕ)) = the ((x + a) ^ 5)
:= by lim_cont

example (_ : a ≠ 0) (_ : x / a > -1 ∧ x / a < 1)
  : lim x (Arcsin ∘ᵈ (Ident /ᵈ Const a)) = the (Real.arcsin (x / a))
:= by lim_cont

example
  : lim x (Arctan ∘ᵈ Exp) = the (Real.arctan (Real.exp x))
:= by lim_cont

example (_ : x > 0)
  : lim x (Cosh ∘ᵈ Ln) = the (Real.cosh (Real.log x))
:= by lim_cont

example (h_a : a > 0)
  : lim x (Expow ⟨a, mem_Ioi.mpr h_a⟩ ∘ᵈ (b •ᵈ Ident)) = the (a ^ (b * x))
:= by lim_cont

example (_ : π > 0)
  : lim x ((1 / √(2 * π)) •ᵈ (Exp ∘ᵈ ((-ᵈ(Ident ^ᵈ (2 : ℕ))) /ᵈ Const 2))) = the (1 / √(2 * π) * Exp ⟨(-x ^ 2 / 2), mem_Iii _⟩)
:= by lim_cont

-- 同样使用函数幂表示任意实指数 a，保留原有 x > 0 的条件。

example (_ : x > 0)
  : lim x (Ln /ᵈ (Ident ^ᵈ Const a)) = the ((Real.log x) / (x ^ a))
:= by lim_cont

example (_ : Real.cos x ≠ 0)
  : lim x (Sin ∘ᵈ (Cos ∘ᵈ Tan)) = the (Real.sin (Real.cos (Real.tan x)))
:= by lim_cont

example
  : lim x ((Abs ∘ᵈ (Ident ^ᵈ (3 : ℕ) -ᵈ Ident)) /ᵈ (Ident ^ᵈ (2 : ℕ) +ᵈ Const 1)) = the (|x ^ 3 - x| / (x ^ 2 + 1))
:= by lim_cont

end


/-! ## 原综合测试中使用 `lim_cont` 的用例 -/

-- 下列两个用例的极限表达式均已翻译，但原证明还使用了
-- lim_equiv、lim_congr、lim_luo。其中 Luo 模块依赖 Cont，不能在这里
-- 反向导入来恢复原证明；保留这些待适配的证明流程，不调整策略实现。

example
  : lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Sin))
      = the (3 / 2)
:= calc
      lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Sin))
    = lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident *ᵈ Ident))
        := by lim_equiv
  _ = lim 0 (((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) -ᵈ Cos) /ᵈ (Ident ^ᵈ (2 : ℕ)))
        := by lim_congr 1; ring
  _ =? lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((2 : ℝ) •ᵈ Ident)) -ᵈ (-ᵈSin))
        /ᵈ ((2 : ℝ) •ᵈ Ident))
        := by lim_luo
  _ = lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((2 : ℝ) •ᵈ Ident)) +ᵈ Sin)
        /ᵈ ((2 : ℝ) •ᵈ Ident))
        := by lim_congr 1; ring
  _ =? lim 0 ((((Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) *ᵈ ((4 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ))))
        +ᵈ (2 : ℝ) •ᵈ (Exp ∘ᵈ (Ident ^ᵈ (2 : ℕ))) +ᵈ Cos) /ᵈ Const 2)
        := by lim_luo
  _ = the (3 / 2)
        := by lim_cont

example
  : lim 1 (((Arcsin ∘ᵈ (Ident ^ᵈ (2 : ℕ) -ᵈ Const 1))
        *ᵈ ((Exp ∘ᵈ (Ident -ᵈ Const 1)) -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln)) = the 2
:= calc
      lim 1 (((Arcsin ∘ᵈ (Ident ^ᵈ (2 : ℕ) -ᵈ Const 1))
        *ᵈ ((Exp ∘ᵈ (Ident -ᵈ Const 1)) -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln))
    = lim 1 (((Ident ^ᵈ (2 : ℕ) -ᵈ Const 1) *ᵈ (Ident -ᵈ Const 1))
        /ᵈ ((Ident -ᵈ Const 1) *ᵈ Ln))
        := by lim_equiv
  _ = lim 1 ((Ident ^ᵈ (2 : ℕ) -ᵈ Const 1) /ᵈ Ln)
        := by lim_congr 1; field
  _ =? lim 1 (((2 : ℝ) •ᵈ Ident) /ᵈ (¹/Ident))
        := by lim_luo
  _ = lim 1 ((2 : ℝ) •ᵈ (Ident ^ᵈ (2 : ℕ)))
        := by lim_congr 1; field
  _ = the 2
        := by lim_cont

-/
