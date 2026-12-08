/-
    «Calculus_21».Derivative.Tactics.Calc
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Expr
import «Calculus_21».Limit.Tactics.Cont


section
variable {Df : RSet} (f : RFunction Df) (x₀ : ℝ)
variable (cond : outParam Prop) (val : outParam (cond → ℝ))

class AutoDeriv where
  eq : ∀ h : cond, D f x₀ = the (val h)

class AutoLeftDeriv where
  eq : ∀ h : cond, D₋ f x₀ = the (val h)

class AutoRightDeriv where
  eq : ∀ h : cond, D₊ f x₀ = the (val h)

end


section
variable {Df : RSet} {f : RFunction Df} {x₀ : ℝ} {cond : Prop} {val : cond → ℝ}

lemma AutoDeriv.dom [AutoDeriv f x₀ cond val] (h : cond) : x₀ ∈ Df :=
  DerivExpr.mem_domain (AutoDeriv.eq (f := f) (x₀ := x₀) h)

lemma AutoLeftDeriv.dom [AutoLeftDeriv f x₀ cond val] (h : cond) : x₀ ∈ Df :=
  LeftDerivExpr.mem_domain (AutoLeftDeriv.eq (f := f) (x₀ := x₀) h)

lemma AutoRightDeriv.dom [AutoRightDeriv f x₀ cond val] (h : cond) : x₀ ∈ Df :=
  RightDerivExpr.mem_domain (AutoRightDeriv.eq (f := f) (x₀ := x₀) h)

end


/-! As for limits, instances take a real point and return a value depending on
their side conditions. Finite derivatives supply the domain proofs needed to
evaluate the original functions at that point. -/

section
variable {Df Dg : RSet} {f : RFunction Df} {g : RFunction Dg}
variable {k x₀ : ℝ} {c₁ c₂ : Prop} {L₁ : c₁ → ℝ} {L₂ : c₂ → ℝ}

instance deriv_SMul [AutoDeriv f x₀ c₁ L₁]
  : AutoDeriv (k •ᵈ f) x₀ c₁ (fun h => k * L₁ h)
:= sorry

instance deriv_Neg [AutoDeriv f x₀ c₁ L₁]
  : AutoDeriv (-ᵈf) x₀ c₁ (fun h => -L₁ h)
:= sorry

instance deriv_Add [AutoDeriv f x₀ c₁ L₁] [AutoDeriv g x₀ c₂ L₂]
  : AutoDeriv (f +ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 + L₂ h.2)
:= sorry

instance deriv_Sub [AutoDeriv f x₀ c₁ L₁] [AutoDeriv g x₀ c₂ L₂]
  : AutoDeriv (f -ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 - L₂ h.2)
:= sorry

instance deriv_Mul [AutoDeriv f x₀ c₁ L₁] [AutoDeriv g x₀ c₂ L₂]
  : AutoDeriv (f *ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 * g ⟨x₀, AutoDeriv.dom (f := g) h.2⟩
        + L₂ h.2 * f ⟨x₀, AutoDeriv.dom (f := f) h.1⟩)
:= sorry

instance deriv_Inv [AutoDeriv f x₀ c₁ L₁]
  : AutoDeriv (¹/f) x₀ (∃ h : c₁, f ⟨x₀, AutoDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => -L₁ h.1 / f ⟨x₀, AutoDeriv.dom (f := f) h.1⟩ ^ 2)
:= sorry

instance deriv_Div [AutoDeriv f x₀ c₁ L₁] [AutoDeriv g x₀ c₂ L₂]
  : AutoDeriv (f /ᵈ g) x₀ (c₁ ∧ ∃ h : c₂, g ⟨x₀, AutoDeriv.dom (f := g) h⟩ ≠ 0)
      (fun h => (L₁ h.1 * g ⟨x₀, AutoDeriv.dom (f := g) h.2.1⟩
        - L₂ h.2.1 * f ⟨x₀, AutoDeriv.dom (f := f) h.1⟩) / g ⟨x₀, AutoDeriv.dom (f := g) h.2.1⟩ ^ 2)
:= sorry

instance deriv_Comp {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoDeriv g x₀ c₁ L₁]
    [∀ h : c₁, AutoDeriv f (g ⟨x₀, AutoDeriv.dom (f := g) h⟩) (c_f h) (L_f h)]
  : AutoDeriv (f ∘ᵈ g) x₀ (∃ h : c₁, c_f h)
      (fun h => L_f h.1 h.2 * L₁ h.1)
:= sorry

instance deriv_Pow [AutoDeriv f x₀ c₁ L₁] [AutoDeriv g x₀ c₂ L₂]
  : AutoDeriv (f ^ᵈ g) x₀ ((∃ h : c₁, 0 < f ⟨x₀, AutoDeriv.dom (f := f) h⟩) ∧ c₂)
      (fun h => f ⟨x₀, AutoDeriv.dom (f := f) h.1.1⟩ ^ g ⟨x₀, AutoDeriv.dom (f := g) h.2⟩
        * (L₂ h.2 * Real.log (f ⟨x₀, AutoDeriv.dom (f := f) h.1.1⟩)
          + g ⟨x₀, AutoDeriv.dom (f := g) h.2⟩ * L₁ h.1.1
            / f ⟨x₀, AutoDeriv.dom (f := f) h.1.1⟩))
:= sorry

instance deriv_Pow_ℕ {n : ℕ} [AutoDeriv f x₀ c₁ L₁]
  : AutoDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

instance deriv_Pow_ℤ {n : ℤ} [AutoDeriv f x₀ c₁ L₁]
  : AutoDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

instance leftderiv_SMul [AutoLeftDeriv f x₀ c₁ L₁]
  : AutoLeftDeriv (k •ᵈ f) x₀ c₁ (fun h => k * L₁ h)
:= sorry

instance leftderiv_Neg [AutoLeftDeriv f x₀ c₁ L₁]
  : AutoLeftDeriv (-ᵈf) x₀ c₁ (fun h => -L₁ h)
:= sorry

instance leftderiv_Add [AutoLeftDeriv f x₀ c₁ L₁] [AutoLeftDeriv g x₀ c₂ L₂]
  : AutoLeftDeriv (f +ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 + L₂ h.2)
:= sorry

instance leftderiv_Sub [AutoLeftDeriv f x₀ c₁ L₁] [AutoLeftDeriv g x₀ c₂ L₂]
  : AutoLeftDeriv (f -ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 - L₂ h.2)
:= sorry

instance leftderiv_Mul [AutoLeftDeriv f x₀ c₁ L₁] [AutoLeftDeriv g x₀ c₂ L₂]
  : AutoLeftDeriv (f *ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 * g ⟨x₀, AutoLeftDeriv.dom (f := g) h.2⟩
        + L₂ h.2 * f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1⟩)
:= sorry

instance leftderiv_Inv [AutoLeftDeriv f x₀ c₁ L₁]
  : AutoLeftDeriv (¹/f) x₀ (∃ h : c₁, f ⟨x₀, AutoLeftDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => -L₁ h.1 / f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1⟩ ^ 2)
:= sorry

instance leftderiv_Div [AutoLeftDeriv f x₀ c₁ L₁] [AutoLeftDeriv g x₀ c₂ L₂]
  : AutoLeftDeriv (f /ᵈ g) x₀ (c₁ ∧ ∃ h : c₂, g ⟨x₀, AutoLeftDeriv.dom (f := g) h⟩ ≠ 0)
      (fun h => (L₁ h.1 * g ⟨x₀, AutoLeftDeriv.dom (f := g) h.2.1⟩
        - L₂ h.2.1 * f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1⟩) / g ⟨x₀, AutoLeftDeriv.dom (f := g) h.2.1⟩ ^ 2)
:= sorry

instance leftderiv_Comp {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoLeftDeriv g x₀ c₁ L₁]
    [∀ h : c₁, AutoDeriv f (g ⟨x₀, AutoLeftDeriv.dom (f := g) h⟩) (c_f h) (L_f h)]
  : AutoLeftDeriv (f ∘ᵈ g) x₀ (∃ h : c₁, c_f h)
      (fun h => L_f h.1 h.2 * L₁ h.1)
:= sorry

instance leftderiv_Pow [AutoLeftDeriv f x₀ c₁ L₁] [AutoLeftDeriv g x₀ c₂ L₂]
  : AutoLeftDeriv (f ^ᵈ g) x₀ ((∃ h : c₁, 0 < f ⟨x₀, AutoLeftDeriv.dom (f := f) h⟩) ∧ c₂)
      (fun h => f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1.1⟩ ^ g ⟨x₀, AutoLeftDeriv.dom (f := g) h.2⟩
        * (L₂ h.2 * Real.log (f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1.1⟩)
          + g ⟨x₀, AutoLeftDeriv.dom (f := g) h.2⟩ * L₁ h.1.1
            / f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1.1⟩))
:= sorry

instance leftderiv_Pow_ℕ {n : ℕ} [AutoLeftDeriv f x₀ c₁ L₁]
  : AutoLeftDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoLeftDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

instance leftderiv_Pow_ℤ {n : ℤ} [AutoLeftDeriv f x₀ c₁ L₁]
  : AutoLeftDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoLeftDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoLeftDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

instance rightderiv_SMul [AutoRightDeriv f x₀ c₁ L₁]
  : AutoRightDeriv (k •ᵈ f) x₀ c₁ (fun h => k * L₁ h)
:= sorry

instance rightderiv_Neg [AutoRightDeriv f x₀ c₁ L₁]
  : AutoRightDeriv (-ᵈf) x₀ c₁ (fun h => -L₁ h)
:= sorry

instance rightderiv_Add [AutoRightDeriv f x₀ c₁ L₁] [AutoRightDeriv g x₀ c₂ L₂]
  : AutoRightDeriv (f +ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 + L₂ h.2)
:= sorry

instance rightderiv_Sub [AutoRightDeriv f x₀ c₁ L₁] [AutoRightDeriv g x₀ c₂ L₂]
  : AutoRightDeriv (f -ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 - L₂ h.2)
:= sorry

instance rightderiv_Mul [AutoRightDeriv f x₀ c₁ L₁] [AutoRightDeriv g x₀ c₂ L₂]
  : AutoRightDeriv (f *ᵈ g) x₀ (c₁ ∧ c₂)
      (fun h => L₁ h.1 * g ⟨x₀, AutoRightDeriv.dom (f := g) h.2⟩
        + L₂ h.2 * f ⟨x₀, AutoRightDeriv.dom (f := f) h.1⟩)
:= sorry

instance rightderiv_Inv [AutoRightDeriv f x₀ c₁ L₁]
  : AutoRightDeriv (¹/f) x₀ (∃ h : c₁, f ⟨x₀, AutoRightDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => -L₁ h.1 / f ⟨x₀, AutoRightDeriv.dom (f := f) h.1⟩ ^ 2)
:= sorry

instance rightderiv_Div [AutoRightDeriv f x₀ c₁ L₁] [AutoRightDeriv g x₀ c₂ L₂]
  : AutoRightDeriv (f /ᵈ g) x₀ (c₁ ∧ ∃ h : c₂, g ⟨x₀, AutoRightDeriv.dom (f := g) h⟩ ≠ 0)
      (fun h => (L₁ h.1 * g ⟨x₀, AutoRightDeriv.dom (f := g) h.2.1⟩
        - L₂ h.2.1 * f ⟨x₀, AutoRightDeriv.dom (f := f) h.1⟩) / g ⟨x₀, AutoRightDeriv.dom (f := g) h.2.1⟩ ^ 2)
:= sorry

instance rightderiv_Comp {c_f : c₁ → Prop} {L_f : ∀ h : c₁, c_f h → ℝ}
    [AutoRightDeriv g x₀ c₁ L₁]
    [∀ h : c₁, AutoDeriv f (g ⟨x₀, AutoRightDeriv.dom (f := g) h⟩) (c_f h) (L_f h)]
  : AutoRightDeriv (f ∘ᵈ g) x₀ (∃ h : c₁, c_f h)
      (fun h => L_f h.1 h.2 * L₁ h.1)
:= sorry

instance rightderiv_Pow [AutoRightDeriv f x₀ c₁ L₁] [AutoRightDeriv g x₀ c₂ L₂]
  : AutoRightDeriv (f ^ᵈ g) x₀ ((∃ h : c₁, 0 < f ⟨x₀, AutoRightDeriv.dom (f := f) h⟩) ∧ c₂)
      (fun h => f ⟨x₀, AutoRightDeriv.dom (f := f) h.1.1⟩ ^ g ⟨x₀, AutoRightDeriv.dom (f := g) h.2⟩
        * (L₂ h.2 * Real.log (f ⟨x₀, AutoRightDeriv.dom (f := f) h.1.1⟩)
          + g ⟨x₀, AutoRightDeriv.dom (f := g) h.2⟩ * L₁ h.1.1
            / f ⟨x₀, AutoRightDeriv.dom (f := f) h.1.1⟩))
:= sorry

instance rightderiv_Pow_ℕ {n : ℕ} [AutoRightDeriv f x₀ c₁ L₁]
  : AutoRightDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoRightDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoRightDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

instance rightderiv_Pow_ℤ {n : ℤ} [AutoRightDeriv f x₀ c₁ L₁]
  : AutoRightDeriv (f ^ᵈ n) x₀ (∃ h : c₁, n > 0 ∨ f ⟨x₀, AutoRightDeriv.dom (f := f) h⟩ ≠ 0)
      (fun h => (n : ℝ) * f ⟨x₀, AutoRightDeriv.dom (f := f) h.1⟩ ^ ((n : ℤ) - 1) * L₁ h.1)
:= sorry

end


/-! Elementary functions use the same real-point and side-condition convention. -/

section
variable {x₀ : ℝ}

instance deriv_Constant {C : ℝ}
  : AutoDeriv (Const C) x₀ True
      (fun _ => 0)
:= sorry

instance deriv_Identity
  : AutoDeriv Ident x₀ True
      (fun _ => 1)
:= sorry

instance deriv_Abs
  : AutoDeriv Abs x₀ (x₀ ≠ 0)
      (fun _ => x₀ / |x₀|)
:= sorry

instance deriv_Sqrt
  : AutoDeriv Sqrt x₀ (x₀ > 0)
      (fun _ => (2 * √x₀)⁻¹)
:= sorry

instance deriv_Power {a : Ioi 0}
  : AutoDeriv (Power a) x₀ (x₀ > 0)
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance deriv_Power' {a : Iic 0}
  : AutoDeriv (Power' a) x₀ (x₀ > 0)
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance deriv_Power_ℤ {n : ℤ}
  : AutoDeriv (ZPower n) x₀ (x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ (n - 1))
:= sorry

instance deriv_Power_ℕ {n : ℕ}
  : AutoDeriv (NPower n) x₀ (n > 0 ∨ x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ ((n : ℤ) - 1))
:= sorry

instance deriv_Exp
  : AutoDeriv Exp x₀ True
      (fun _ => Exp ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Expow {a : Ioi 0}
  : AutoDeriv (Expow a) x₀ True
      (fun _ => Real.log a * Expow a ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Ln
  : AutoDeriv Ln x₀ (x₀ > 0)
      (fun _ => x₀⁻¹)
:= sorry

instance deriv_Log {a : {a : ℝ | a > 0 ∧ a ≠ 1}}
  : AutoDeriv (Log a) x₀ (x₀ > 0)
      (fun _ => (Real.log a * x₀)⁻¹)
:= sorry

instance deriv_Sin
  : AutoDeriv Sin x₀ True
      (fun _ => Cos ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Cos
  : AutoDeriv Cos x₀ True
      (fun _ => -Sin ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Tan
  : AutoDeriv Tan x₀ (Real.cos x₀ ≠ 0)
      (fun h => Sec ⟨x₀, h⟩ ^ 2)
:= sorry

instance deriv_Cot
  : AutoDeriv Cot x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Csc ⟨x₀, h⟩ ^ 2)
:= sorry

instance deriv_Sec
  : AutoDeriv Sec x₀ (Real.cos x₀ ≠ 0)
      (fun h => Tan ⟨x₀, h⟩ * Sec ⟨x₀, h⟩)
:= sorry

instance deriv_Csc
  : AutoDeriv Csc x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Cot ⟨x₀, h⟩ * Csc ⟨x₀, h⟩)
:= sorry

instance deriv_Sinh
  : AutoDeriv Sinh x₀ True
      (fun _ => Cosh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Cosh
  : AutoDeriv Cosh x₀ True
      (fun _ => Sinh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Tanh
  : AutoDeriv Tanh x₀ True
      (fun _ => Sech ⟨x₀, mem_Iii x₀⟩ ^ 2)
:= sorry

instance deriv_Coth
  : AutoDeriv Coth x₀ (x₀ ≠ 0)
      (fun h => -Csch ⟨x₀, h⟩ ^ 2)
:= sorry

instance deriv_Sech
  : AutoDeriv Sech x₀ True
      (fun _ => -Tanh ⟨x₀, mem_Iii x₀⟩ * Sech ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance deriv_Csch
  : AutoDeriv Csch x₀ (x₀ ≠ 0)
      (fun h => -Coth ⟨x₀, h⟩ * Csch ⟨x₀, h⟩)
:= sorry

instance deriv_Arcsin
  : AutoDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => 1 / √(1 - x₀ ^ 2))
:= sorry

instance deriv_Arccos
  : AutoDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => -1 / √(1 - x₀ ^ 2))
:= sorry

instance deriv_Arctan
  : AutoDeriv Arctan x₀ True
      (fun _ => (1 + x₀ ^ 2)⁻¹)
:= sorry

instance deriv_Arccot
  : AutoDeriv Arccot x₀ True
      (fun _ => -1 / (1 + x₀ ^ 2))
:= sorry

instance deriv_Arcsec
  : AutoDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => 1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

instance deriv_Arccsc
  : AutoDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => -1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

instance leftderiv_Constant {C : ℝ}
  : AutoLeftDeriv (Const C) x₀ True
      (fun _ => 0)
:= sorry

instance leftderiv_Identity
  : AutoLeftDeriv Ident x₀ True
      (fun _ => 1)
:= sorry

instance leftderiv_Abs
  : AutoLeftDeriv Abs x₀ (x₀ ≠ 0)
      (fun _ => x₀ / |x₀|)
:= sorry

instance leftderiv_Sqrt
  : AutoLeftDeriv Sqrt x₀ (x₀ > 0)
      (fun _ => (2 * √x₀)⁻¹)
:= sorry

instance leftderiv_Power {a : Ioi 0}
  : AutoLeftDeriv (Power a) x₀ (x₀ > 0)
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance leftderiv_Power' {a : Iic 0}
  : AutoLeftDeriv (Power' a) x₀ (x₀ > 0)
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance leftderiv_Power_ℤ {n : ℤ}
  : AutoLeftDeriv (ZPower n) x₀ (x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ (n - 1))
:= sorry

instance leftderiv_Power_ℕ {n : ℕ}
  : AutoLeftDeriv (NPower n) x₀ (n > 0 ∨ x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ ((n : ℤ) - 1))
:= sorry

instance leftderiv_Exp
  : AutoLeftDeriv Exp x₀ True
      (fun _ => Exp ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Expow {a : Ioi 0}
  : AutoLeftDeriv (Expow a) x₀ True
      (fun _ => Real.log a * Expow a ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Ln
  : AutoLeftDeriv Ln x₀ (x₀ > 0)
      (fun _ => x₀⁻¹)
:= sorry

instance leftderiv_Log {a : {a : ℝ | a > 0 ∧ a ≠ 1}}
  : AutoLeftDeriv (Log a) x₀ (x₀ > 0)
      (fun _ => (Real.log a * x₀)⁻¹)
:= sorry

instance leftderiv_Sin
  : AutoLeftDeriv Sin x₀ True
      (fun _ => Cos ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Cos
  : AutoLeftDeriv Cos x₀ True
      (fun _ => -Sin ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Tan
  : AutoLeftDeriv Tan x₀ (Real.cos x₀ ≠ 0)
      (fun h => Sec ⟨x₀, h⟩ ^ 2)
:= sorry

instance leftderiv_Cot
  : AutoLeftDeriv Cot x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Csc ⟨x₀, h⟩ ^ 2)
:= sorry

instance leftderiv_Sec
  : AutoLeftDeriv Sec x₀ (Real.cos x₀ ≠ 0)
      (fun h => Tan ⟨x₀, h⟩ * Sec ⟨x₀, h⟩)
:= sorry

instance leftderiv_Csc
  : AutoLeftDeriv Csc x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Cot ⟨x₀, h⟩ * Csc ⟨x₀, h⟩)
:= sorry

instance leftderiv_Sinh
  : AutoLeftDeriv Sinh x₀ True
      (fun _ => Cosh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Cosh
  : AutoLeftDeriv Cosh x₀ True
      (fun _ => Sinh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Tanh
  : AutoLeftDeriv Tanh x₀ True
      (fun _ => Sech ⟨x₀, mem_Iii x₀⟩ ^ 2)
:= sorry

instance leftderiv_Coth
  : AutoLeftDeriv Coth x₀ (x₀ ≠ 0)
      (fun h => -Csch ⟨x₀, h⟩ ^ 2)
:= sorry

instance leftderiv_Sech
  : AutoLeftDeriv Sech x₀ True
      (fun _ => -Tanh ⟨x₀, mem_Iii x₀⟩ * Sech ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance leftderiv_Csch
  : AutoLeftDeriv Csch x₀ (x₀ ≠ 0)
      (fun h => -Coth ⟨x₀, h⟩ * Csch ⟨x₀, h⟩)
:= sorry

instance leftderiv_Arcsin
  : AutoLeftDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => 1 / √(1 - x₀ ^ 2))
:= sorry

instance leftderiv_Arccos
  : AutoLeftDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => -1 / √(1 - x₀ ^ 2))
:= sorry

instance leftderiv_Arctan
  : AutoLeftDeriv Arctan x₀ True
      (fun _ => (1 + x₀ ^ 2)⁻¹)
:= sorry

instance leftderiv_Arccot
  : AutoLeftDeriv Arccot x₀ True
      (fun _ => -1 / (1 + x₀ ^ 2))
:= sorry

instance leftderiv_Arcsec
  : AutoLeftDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => 1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

instance leftderiv_Arccsc
  : AutoLeftDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => -1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

instance rightderiv_Constant {C : ℝ}
  : AutoRightDeriv (Const C) x₀ True
      (fun _ => 0)
:= sorry

instance rightderiv_Identity
  : AutoRightDeriv Ident x₀ True
      (fun _ => 1)
:= sorry

instance rightderiv_Abs
  : AutoRightDeriv Abs x₀ (x₀ ≠ 0)
      (fun _ => x₀ / |x₀|)
:= sorry

instance rightderiv_Sqrt
  : AutoRightDeriv Sqrt x₀ (x₀ > 0)
      (fun _ => (2 * √x₀)⁻¹)
:= sorry

instance rightderiv_Power {a : Ioi 0}
  : AutoRightDeriv (Power a) x₀ (x₀ > 0 ∨ ((a : ℝ) ≥ 1 ∧ x₀ = 0))
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance rightderiv_Power' {a : Iic 0}
  : AutoRightDeriv (Power' a) x₀ (x₀ > 0)
      (fun _ => (a : ℝ) * x₀ ^ ((a : ℝ) - 1))
:= sorry

instance rightderiv_Power_ℤ {n : ℤ}
  : AutoRightDeriv (ZPower n) x₀ (x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ (n - 1))
:= sorry

instance rightderiv_Power_ℕ {n : ℕ}
  : AutoRightDeriv (NPower n) x₀ (n > 0 ∨ x₀ ≠ 0)
      (fun _ => (n : ℝ) * x₀ ^ ((n : ℤ) - 1))
:= sorry

instance rightderiv_Exp
  : AutoRightDeriv Exp x₀ True
      (fun _ => Exp ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Expow {a : Ioi 0}
  : AutoRightDeriv (Expow a) x₀ True
      (fun _ => Real.log a * Expow a ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Ln
  : AutoRightDeriv Ln x₀ (x₀ > 0)
      (fun _ => x₀⁻¹)
:= sorry

instance rightderiv_Log {a : {a : ℝ | a > 0 ∧ a ≠ 1}}
  : AutoRightDeriv (Log a) x₀ (x₀ > 0)
      (fun _ => (Real.log a * x₀)⁻¹)
:= sorry

instance rightderiv_Sin
  : AutoRightDeriv Sin x₀ True
      (fun _ => Cos ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Cos
  : AutoRightDeriv Cos x₀ True
      (fun _ => -Sin ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Tan
  : AutoRightDeriv Tan x₀ (Real.cos x₀ ≠ 0)
      (fun h => Sec ⟨x₀, h⟩ ^ 2)
:= sorry

instance rightderiv_Cot
  : AutoRightDeriv Cot x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Csc ⟨x₀, h⟩ ^ 2)
:= sorry

instance rightderiv_Sec
  : AutoRightDeriv Sec x₀ (Real.cos x₀ ≠ 0)
      (fun h => Tan ⟨x₀, h⟩ * Sec ⟨x₀, h⟩)
:= sorry

instance rightderiv_Csc
  : AutoRightDeriv Csc x₀ (Real.sin x₀ ≠ 0)
      (fun h => -Cot ⟨x₀, h⟩ * Csc ⟨x₀, h⟩)
:= sorry

instance rightderiv_Sinh
  : AutoRightDeriv Sinh x₀ True
      (fun _ => Cosh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Cosh
  : AutoRightDeriv Cosh x₀ True
      (fun _ => Sinh ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Tanh
  : AutoRightDeriv Tanh x₀ True
      (fun _ => Sech ⟨x₀, mem_Iii x₀⟩ ^ 2)
:= sorry

instance rightderiv_Coth
  : AutoRightDeriv Coth x₀ (x₀ ≠ 0)
      (fun h => -Csch ⟨x₀, h⟩ ^ 2)
:= sorry

instance rightderiv_Sech
  : AutoRightDeriv Sech x₀ True
      (fun _ => -Tanh ⟨x₀, mem_Iii x₀⟩ * Sech ⟨x₀, mem_Iii x₀⟩)
:= sorry

instance rightderiv_Csch
  : AutoRightDeriv Csch x₀ (x₀ ≠ 0)
      (fun h => -Coth ⟨x₀, h⟩ * Csch ⟨x₀, h⟩)
:= sorry

instance rightderiv_Arcsin
  : AutoRightDeriv Arcsin x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => 1 / √(1 - x₀ ^ 2))
:= sorry

instance rightderiv_Arccos
  : AutoRightDeriv Arccos x₀ (x₀ > -1 ∧ x₀ < 1)
      (fun _ => -1 / √(1 - x₀ ^ 2))
:= sorry

instance rightderiv_Arctan
  : AutoRightDeriv Arctan x₀ True
      (fun _ => (1 + x₀ ^ 2)⁻¹)
:= sorry

instance rightderiv_Arccot
  : AutoRightDeriv Arccot x₀ True
      (fun _ => -1 / (1 + x₀ ^ 2))
:= sorry

instance rightderiv_Arcsec
  : AutoRightDeriv Arcsec x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => 1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

instance rightderiv_Arccsc
  : AutoRightDeriv Arccsc x₀ (x₀ < -1 ∨ x₀ > 1)
      (fun _ => -1 / (|x₀| * √(x₀ ^ 2 - 1)))
:= sorry

end

section
variable {Df : RSet} {f : RFunction Df} {x₀ : ℝ} {cond : Prop} {val : cond → ℝ}

lemma autoDeriv [AutoDeriv f x₀ cond val]
  : ∀ h : cond, D f x₀ = the (val h)
:= AutoDeriv.eq

lemma autoLeftDeriv [AutoLeftDeriv f x₀ cond val]
  : ∀ h : cond, D₋ f x₀ = the (val h)
:= AutoLeftDeriv.eq

lemma autoRightDeriv [AutoRightDeriv f x₀ cond val]
  : ∀ h : cond, D₊ f x₀ = the (val h)
:= AutoRightDeriv.eq

end


/-- Calculate derivatives of real functions at real points.
Domain and nonzero conditions are combined with the conditions for the inner
derivatives, and values may depend on proofs of those conditions.
One-sided compositions use the two-sided derivative of the outer function. -/
macro "deriv_calc" : tactic => `(tactic| focus
  intros
  try elementary_simp
  simp (discharger := (
    try dsimp only [DHSMul.hSMul, DHAdd.hAdd, DNeg.neg, DHSub.hSub, DHMul.hMul,
      DInv.inv, DHDiv.hDiv, DHPow.hPow, DHComp.hComp,
      RFunction.smul, RFunction.add, RFunction.neg, RFunction.sub,
      RFunction.mul, RFunction.inv, RFunction.div, RFunction.pow, RFunction.comp]
    try unfold_func
    try elementary_simp
    auto_limit_side_condition
  )) only [autoDeriv, autoLeftDeriv, autoRightDeriv]
  try dsimp only [DHSMul.hSMul, DHAdd.hAdd, DNeg.neg, DHSub.hSub, DHMul.hMul,
    DInv.inv, DHDiv.hDiv, DHPow.hPow, DHComp.hComp,
    RFunction.smul, RFunction.add, RFunction.neg, RFunction.sub,
    RFunction.mul, RFunction.inv, RFunction.div, RFunction.pow, RFunction.comp]
  try unfold_func
  try expr_simp
  try auto_solver
)

script_macro «deriv_calc» "deriv_calc" => `(tactic| deriv_calc)
script_info «deriv_calc» {
  template := [{
    lang := zh, tag := "计算",
    content := ""
  }, {
    lang := en, tag := "Calculator",
    content := ""
  }]
}



section
variable {x : ℝ}

example
  : D₋ Sin x + D₊ Cos x = the (Real.cos x - Real.sin x)
:= by deriv_calc

example (h : x > 0)
  : D Ln x = the x⁻¹
:= by deriv_calc

example
  : D (Sin +ᵈ Cos) 0 = the 1
:= by deriv_calc

example
  : D (Ln ∘ᵈ Exp) 0 = the 1
:= by deriv_calc

example (a : Ioi 0) (h : (a : ℝ) ≥ 1)
  : D₊ (Power a) 0 = the ((a : ℝ) * (0 : ℝ) ^ ((a : ℝ) - 1))
:= by deriv_calc

example
  : D (Const 1 /ᵈ Ident) 2 = the (-(1 / 4 : ℝ))
:= by deriv_calc

example
  : D (Ln ∘ᵈ (Ident +ᵈ Const 1)) 1 = the (1 / 2 : ℝ)
:= by deriv_calc

example
  : D Ln (-1) = diverg
:= by rw [DerivExpr, dif_neg (show (-1 : ℝ) ∉ Ioi 0 by norm_num)]

end
