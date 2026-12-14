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

decl_info names LimitPosition.both + [
  en => "both-side (LimitPosition)" ; zh => "双侧 (LimitPosition)" ]
decl_info names LimitPosition.left + [
  en => "left-side (LimitPosition)" ; zh => "左侧 (LimitPosition)" ]
decl_info names LimitPosition.right + [
  en => "right-side (LimitPosition)" ; zh => "右侧 (LimitPosition)" ]
decl_info names LimitPosition.posInfty + [
  en => "positive infinity (LimitPosition)" ; zh => "正无穷 (LimitPosition)" ]
decl_info names LimitPosition.negInfty + [
  en => "negative infinity (LimitPosition)" ; zh => "负无穷 (LimitPosition)" ]
decl_info names LimitPosition.unsignedInfty + [
  en => "infinity (LimitPosition)" ; zh => "无穷远 (LimitPosition)" ]

decl_info wrapper LimitPosition.both 0
decl_info templates LimitPosition.left + [
  "common" => template% ${ arg(0) r"^-" }$ ]
decl_info templates LimitPosition.right + [
  "common" => template% ${ arg(0) r"^+" }$ ]
decl_info templates LimitPosition.posInfty + [
  "common" => template% ${ r"+\infty" }$ ]
decl_info templates LimitPosition.negInfty + [
  "common" => template% ${ r"-\infty" }$ ]
decl_info templates LimitPosition.unsignedInfty + [
  "common" => template% ${ r"\infty" }$ ]

instance : Coe ℝ LimitPosition := ⟨LimitPosition.both⟩
instance : OfNat LimitPosition 0 := ⟨LimitPosition.both 0⟩
instance : OfNat LimitPosition 1 := ⟨LimitPosition.both 1⟩
postfix:max "⁻" => LimitPosition.left
postfix:max "⁺" => LimitPosition.right
notation:max "+∞" => LimitPosition.posInfty
notation:max "-∞" => LimitPosition.negInfty
notation:max "∞" => LimitPosition.unsignedInfty

inductive AsymptoticExpr (𝕒 : LimitPosition) (𝕩 : String)
| num (a : ℝ)
| var
| o (A : AsymptoticExpr 𝕒 𝕩)
| neg (A : AsymptoticExpr 𝕒 𝕩)
| add (A B : AsymptoticExpr 𝕒 𝕩)
| sub (A B : AsymptoticExpr 𝕒 𝕩)
| mul (A B : AsymptoticExpr 𝕒 𝕩)
| div (A B : AsymptoticExpr 𝕒 𝕩)
| pow (A B : AsymptoticExpr 𝕒 𝕩)
| abs (A : AsymptoticExpr 𝕒 𝕩)
| sqrt (A : AsymptoticExpr 𝕒 𝕩)
| rfun (f : RFunction) (A : AsymptoticExpr 𝕒 𝕩)
| rfun' (f : ℝ' → ℝ') (A : AsymptoticExpr 𝕒 𝕩)
| unknown

decl_info names AsymptoticExpr.num + [
  en => "number (AsymptoticExpr)" ; zh => "数值 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.var + [
  en => "variable (AsymptoticExpr)" ; zh => "变量 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.o + [
  en => "o-notation (AsymptoticExpr)" ; zh => "o记号 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.neg + [
  en => "negation (AsymptoticExpr)" ; zh => "取负 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.add + [
  en => "addition (AsymptoticExpr)" ; zh => "加法 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.sub + [
  en => "subtraction (AsymptoticExpr)" ; zh => "减法 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.mul + [
  en => "multiplication (AsymptoticExpr)" ; zh => "乘法 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.div + [
  en => "division (AsymptoticExpr)" ; zh => "除法 (AsymptoticExpr)" ]
decl_info names AsymptoticExpr.pow + [
  en => "power (AsymptoticExpr)" ; zh => "幂 (AsymptoticExpr)" ]

decl_info wrapper AsymptoticExpr.num 2
decl_info wrapper AsymptoticExpr.var 1
decl_info templates AsymptoticExpr.o + [
  "common" => template% ${ r"o\left(" arg(0) r"\right)" }$ ]
decl_info alias AsymptoticExpr.neg -> Neg.neg
decl_info alias AsymptoticExpr.add -> HAdd.hAdd
decl_info alias AsymptoticExpr.sub -> HSub.hSub
decl_info alias AsymptoticExpr.mul -> HMul.hMul
decl_info alias AsymptoticExpr.div -> HDiv.hDiv
decl_info alias AsymptoticExpr.pow -> HPow.hPow

namespace AsymptoticExpr
variable {𝕒 : LimitPosition} {𝕩 : String} {A B : AsymptoticExpr 𝕒 𝕩}

def sem : AsymptoticExpr 𝕒 𝕩 → Set RFunction
| .num a      => { 𝕗 | 𝕗 = fun _ ↦ ↑'a }
| .var        => { 𝕗 | 𝕗 = fun x ↦ ↑'x }
| .o A        => { 𝕗 | ∃ f ∈ sem A, sem_o 𝕗 f 𝕒 }
| .neg A      => { 𝕗 | ∃ f ∈ sem A, 𝕗 = -f }
| .add A B    => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f + g }
| .sub A B    => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f - g }
| .mul A B    => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f * g }
| .div A B    => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = f / g }
| .pow A B    => { 𝕗 | ∃ f ∈ sem A, ∃ g ∈ sem B, 𝕗 = fun x ↦ f x ^ g x }
| .abs A      => { 𝕗 | ∃ f ∈ sem A, 𝕗 = Real'.abs ∘ f }
| .sqrt A     => { 𝕗 | ∃ f ∈ sem A, 𝕗 = Real'.sqrt ∘ f }
| .rfun f A   => { 𝕗 | ∃ g ∈ sem A, 𝕗 = ⇧f ∘ g }
| .rfun' f A  => { 𝕗 | ∃ g ∈ sem A, 𝕗 = f ∘ g }
| .unknown    => Set.univ
where
sem_o (f g : RFunction) : LimitPosition → Prop
| .both x₀        => FuncLimit (f / g) x₀ 0
| .left x₀        => LeftLimit (f / g) x₀ 0
| .right x₀       => RightLimit (f / g) x₀ 0
| .posInfty       => PosInftyLimit (f / g) 0
| .negInfty       => NegInftyLimit (f / g) 0
| .unsignedInfty  => InftyLimit (f / g) 0

instance : PolySystem (AsymptoticExpr 𝕒 𝕩) where
  fallbackCore A B := A.sem ⊆ B.sem

instance : PolySystemWithTop (AsymptoticExpr 𝕒 𝕩) where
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

section
variable {𝕒 : LimitPosition}

/-
instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A + B) where
  map_fallbackCore_left _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, h hf, g, hg, hfg⟩
  map_fallbackCore_right _ _ _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

instance : PolyCongr (fun A : AsymptoticExpr 𝕒 ↦ -A) where
  map_fallbackCore h :=
    pe_of_fallbackCore fun _ ⟨f, hf, hnf⟩ ↦ ⟨f, h hf, hnf⟩

instance : PolyCongr₂ (fun A B : AsymptoticExpr 𝕒 ↦ A - B) where
  map_fallbackCore_left _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, h hf, g, hg, hfg⟩
  map_fallbackCore_right _ _ _ h :=
    pe_of_fallbackCore fun _ ⟨f, hf, g, hg, hfg⟩ ↦ ⟨f, hf, g, h hg, hfg⟩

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
-/

end

end Calculus_21
