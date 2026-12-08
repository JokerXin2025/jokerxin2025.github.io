/-
    «Calculus_21».Limit.Infinitesimal.Expr.Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import PolyCalc
import «Calculus_21».Limit.Infinitesimal.LittleORules


inductive AsymptoticValue (a : ℝ)
| principal (f : ℝ → ℝ)
| o (g : ℝ → ℝ)
| O (g : ℝ → ℝ)
| add (A B : AsymptoticValue a)
| neg (A : AsymptoticValue a)
| mul (A B : AsymptoticValue a)
| div (A B : AsymptoticValue a)
| unknown

namespace AsymptoticValue
variable {a : ℝ} {A B : AsymptoticValue a}

def natPow (A : AsymptoticValue a) : ℕ → AsymptoticValue a
| 0     => .principal 1
| n + 1 => .mul A <| natPow A n

instance : Add (AsymptoticValue a) := ⟨.add⟩
instance : Neg (AsymptoticValue a) := ⟨.neg⟩
instance : Sub (AsymptoticValue a) := ⟨(· + -·)⟩
instance : Mul (AsymptoticValue a) := ⟨.mul⟩
instance : Div (AsymptoticValue a) := ⟨.div⟩
instance : SMul ℝ (AsymptoticValue a) := ⟨fun k A ↦ .mul (.principal (const k)) A⟩
instance : Pow (AsymptoticValue a) ℕ := ⟨natPow⟩

def sem : AsymptoticValue a → Set (ℝ → ℝ)
| .principal f  => {r | r = f}
| .o g          => {r | LittleOAt a r g}
| .O g          => {r | BigOAt a r g}
| .add A B      => {r | ∃ f ∈ sem A, ∃ g ∈ sem B, r = f + g}
| .neg A        => {r | ∃ f ∈ sem A, r = -f}
| .mul A B      => {r | ∃ f ∈ sem A, ∃ g ∈ sem B, r = f * g}
| .div A B      => {r | ∃ f ∈ sem A, ∃ g ∈ sem B, r = f / g}
| .unknown      => Set.univ

instance : PolySystem (AsymptoticValue a) where
  fallbackCore A B := A.sem ⊆ B.sem

instance : PolySystemWithTop (AsymptoticValue a) where
  top := .unknown
  terminal := fun _ => PolyCalc.pe_of_fallbackCore <| by tauto_set

theorem pe_iff_sem_subset
  : A =. B ↔ A.sem ⊆ B.sem
:= by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ _ _ => tauto_set
  · intro h
    exact PolyCalc.pe_of_fallbackCore h

end AsymptoticValue

def PrincipalExpr (a : ℝ) (f : ℝ → ℝ) : AsymptoticValue a :=
  .principal f
def oExpr (a : ℝ) (f : ℝ → ℝ) : AsymptoticValue a :=
  .o f
def OExpr (a : ℝ) (f : ℝ → ℝ) : AsymptoticValue a :=
  .O f

class AsymptoticContext where
  point : ℝ

-- approach zero by default
instance (priority := low) : AsymptoticContext := ⟨0⟩

abbrev PrincipalExpr.current [ctx : AsymptoticContext] (f : ℝ → ℝ) :=
  PrincipalExpr ctx.point f
abbrev oExpr.current [ctx : AsymptoticContext] (f : ℝ → ℝ) :=
  oExpr ctx.point f
abbrev OExpr.current [ctx : AsymptoticContext] (f : ℝ → ℝ) :=
  OExpr ctx.point f

notation "princ" => PrincipalExpr.current
notation "o" "(" f ")" => oExpr.current f
notation "O" "(" f ")" => OExpr.current f
instance {a : ℝ} : Coe (ℝ → ℝ) (AsymptoticValue a) := ⟨PrincipalExpr a⟩

macro "asy_at" a:term "=>" body:term : term => `(term|
  letI : AsymptoticContext := ⟨$a⟩; $body
)

macro "asy_at" a:term : tactic => `(tactic|
  letI : AsymptoticContext := ⟨$a⟩
)

namespace PrincipalExpr
variable {a : ℝ} {f g : ℝ → ℝ}

theorem o_spec : PrincipalExpr a f =. oExpr a g ↔ LittleOAt a f g := by
  rw [AsymptoticValue.pe_iff_sem_subset]
  exact ⟨fun h => h rfl, fun h r hr => hr ▸ h⟩

theorem O_spec : PrincipalExpr a f =. OExpr a g ↔ BigOAt a f g := by
  rw [AsymptoticValue.pe_iff_sem_subset]
  exact ⟨fun h => h rfl, fun h r hr => hr ▸ h⟩

end PrincipalExpr
