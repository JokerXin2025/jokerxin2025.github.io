/-
    «Calculus_21».PolyCalc.AsymptoticExpr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Limit.Defs.Func

open PolyCalc


namespace Calculus_21

inductive LimitPosition
| both (x₀ : ℝ)
| left (x₀ : ℝ)
| right (x₀ : ℝ)
| posInfty
| negInfty
| unsignedInfty

instance : Coe ℝ LimitPosition := ⟨LimitPosition.both⟩
instance (n : ℕ) : OfNat LimitPosition n := ⟨LimitPosition.both ↑n⟩
postfix:max "⁻" => LimitPosition.left
postfix:max "⁺" => LimitPosition.right
notation:max "+∞" => LimitPosition.posInfty
notation:max "-∞" => LimitPosition.negInfty
notation:max "∞" => LimitPosition.unsignedInfty

inductive AsymptoticExpr (𝕒 : LimitPosition)
| principal (f : RFunction)
| o (g : RFunction)
| o1
| add (A B : AsymptoticExpr 𝕒)
| neg (A : AsymptoticExpr 𝕒)
| mul (A B : AsymptoticExpr 𝕒)
| div (A B : AsymptoticExpr 𝕒)
| unknown

namespace AsymptoticExpr
variable {𝕒 : LimitPosition} {A B : AsymptoticExpr 𝕒}

def npow : ℕ → AsymptoticExpr 𝕒 → AsymptoticExpr 𝕒
| 0     => fun _ ↦ .principal 1
| n + 1 => fun A ↦ .mul A (npow n A)

instance : Add (AsymptoticExpr 𝕒) := ⟨.add⟩
instance : Neg (AsymptoticExpr 𝕒) := ⟨.neg⟩
instance : Sub (AsymptoticExpr 𝕒) := ⟨(· + -·)⟩
instance : Mul (AsymptoticExpr 𝕒) := ⟨.mul⟩
instance : Div (AsymptoticExpr 𝕒) := ⟨.div⟩
instance : SMul ℝ (AsymptoticExpr 𝕒) := ⟨fun k A ↦ .mul (.principal (Const k)) A⟩
instance : NPow (AsymptoticExpr 𝕒) := ⟨.npow⟩

def sem : AsymptoticExpr 𝕒 → Set RFunction
| .principal f  => { 𝕗 | 𝕗 = f }
| .o g          => { 𝕗 | sem_o 𝕗 g 𝕒 }
| .o1           => { 𝕗 | sem_o1 𝕗 𝕒 }
| .add A B      => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f + g }
| .neg A        => { 𝕗 | ∃ f ∈ sem A, 𝕗 = -f }
| .mul A B      => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f * g }
| .div A B      => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f / g }
| .unknown      => Set.univ
where
sem_o (f g : RFunction) : LimitPosition → Prop
| .both x₀        => FuncLimit (f / g) x₀ 0
| .left x₀        => LeftLimit (f / g) x₀ 0
| .right x₀       => LeftLimit (f / g) x₀ 0
| .posInfty       => PosInftyLimit (f / g) 0
| .negInfty       => NegInftyLimit (f / g) 0
| .unsignedInfty  => InftyLimit (f / g) 0
sem_o1 (f : RFunction) : LimitPosition → Prop
| .both x₀        => FuncLimit f x₀ 0
| .left x₀        => LeftLimit f x₀ 0
| .right x₀       => LeftLimit f x₀ 0
| .posInfty       => PosInftyLimit f 0
| .negInfty       => NegInftyLimit f 0
| .unsignedInfty  => InftyLimit f 0

instance : PolySystem (AsymptoticExpr 𝕒) where
  fallbackCore A B := A.sem ⊆ B.sem

instance : PolySystemWithTop (AsymptoticExpr 𝕒) where
  top := .unknown
  terminal := fun _ => pe_of_fallbackCore <| by tauto_set

theorem pe_iff_sem_subset
  : A =. B ↔ A.sem ⊆ B.sem
:= by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ _ _ => tauto_set
  · intro h
    exact pe_of_fallbackCore h

end AsymptoticExpr

class AsymptoticContext where
  point : LimitPosition

-- approach zero by default
instance (priority := low) : AsymptoticContext := ⟨.both 0⟩

section
variable [ctx : AsymptoticContext] (f g : RFunction)

@[reducible] def PrincipalExpr : AsymptoticExpr ctx.point := .principal f
@[reducible] def oExpr : AsymptoticExpr ctx.point := .o g
@[reducible] def o1Expr : AsymptoticExpr ctx.point := .o1

end

notation "princ" => PrincipalExpr
notation "o(" f ")" => oExpr f
notation "o1" => o1Expr
instance {𝕒 : LimitPosition} : Coe RFunction (AsymptoticExpr 𝕒) := ⟨.principal⟩

-- TODO: remove the «» notation
macro "asy_at" 𝕒:term "=>" «body»:term : term => `(term|
  letI : AsymptoticContext := ⟨$𝕒⟩; $body
)

macro "asy_at" 𝕒:term : tactic => `(tactic|
  letI : AsymptoticContext := ⟨$𝕒⟩
)

open AsymptoticExpr
variable {𝕒 : LimitPosition}

instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A + B) where
  map_fallbackCore_left _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, h hf, g, hg, hfg⟩
  map_fallbackCore_right _ _ _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

instance : PolyCongr (fun A : AsymptoticExpr 𝕒 ↦ -A) where
  map_fallbackCore h :=
    pe_of_fallbackCore fun _ ⟨f, hf, hnf⟩ ↦ ⟨f, h hf, hnf⟩

instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A - B) := by
  apply PolyCongr₂.of_congr
  intro _ _ _ _ hA hB
  apply PolyCongr₂.congr (fun x y : AsymptoticExpr 𝕒 ↦ x + y) hA
  exact PolyCongr.congr (fun x : AsymptoticExpr 𝕒 ↦ -x) hB

instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A * B) where
  map_fallbackCore_left _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, h hf, g, hg, hfg⟩
  map_fallbackCore_right _ _ _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A / B) where
  map_fallbackCore_left _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, h hf, g, hg, hfg⟩
  map_fallbackCore_right _ _ _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

instance (n : ℕ) : PolyCongr (fun A : AsymptoticExpr 𝕒 ↦ A ^ n) where
  map_fallbackCore h := by
    induction n with
    | zero => rfl
    | succ n ih => exact PolyCongr₂.congr (· * ·) (pe_of_fallbackCore h) ih

instance (k : ℝ) : PolyCongr (fun A : AsymptoticExpr 𝕒 ↦ k • A) where
  map_fallbackCore h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

end Calculus_21
