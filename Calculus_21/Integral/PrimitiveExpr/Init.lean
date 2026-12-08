/-
    «Calculus_21».Integral.PrimitiveExpr.Init
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Function.CountableZeros
import «Calculus_21».Derivative.Elementary
import «Calculus_21».Derivative.Tactics.Calc


def PrimitiveEquivalent (f g : ℝ → ℝ) : Prop :=
  ∃ A : Set ℝ, A.Countable ∧ ∀ x ∉ A, D (f - g) x = the 0

namespace PrimitiveEquivalent
variable {k : ℝ} {f g h f' g' : ℝ → ℝ}
scoped infix:50 " ~ " => PrimitiveEquivalent

theorem of_sub_const {C : ℝ}
  : (∀ x, f x - g x = C) → f ~ g
:= by
  intro h_diff
  script_exists ∅ with Set.countable_empty
  intro x _
  have heq : (f - g) = fun _ ↦ C := by funext t; exact h_diff t
  rw [heq, DerivExprRule.Constant]

@[refl]
theorem refl
  : f ~ f
:= of_sub_const fun _ => sub_self _

@[symm]
theorem symm
  : f ~ g → g ~ f
:= by
  intro h
  obtain ⟨S, h_count, hs⟩ := h
  script_exists S with h_count
  intro x h_x
  change_to =.
  calc
    _  =  D (- (f - g)) x
          := by congr; grind
    _  =. - D (f - g) x
          := by deriv_neg
    _  =  the 0
          := by rw [hs x h_x]; expr_simp; grind

@[trans]
theorem trans
  : f ~ g → g ~ h → f ~ h
:= by
  intro h₁ h₂
  obtain ⟨S₁, h_count₁, hs⟩ := h₁
  obtain ⟨S₂, h_count₂, ht⟩ := h₂
  script_exists S₁ ∪ S₂ with h_count₁.union h_count₂
  intro x hx
  have hx' : x ∉ S₁ ∧ x ∉ S₂ := by tauto_set
  change_to =.
  calc
    _  =  D ((f - g) + (g - h)) x
          := by congr; grind
    _  =. D (f - g) x + D (g - h) x
          := by deriv_add
    _  =  the 0
          := by rw [hs x hx'.1, ht x hx'.2]; expr_simp; grind

end PrimitiveEquivalent

inductive PrimitiveValue
| primitive (f : ℝ → ℝ)
| unknown

namespace PrimitiveValue

inductive fallbackCore : PrimitiveValue → PrimitiveValue → Prop
| core {F G : ℝ → ℝ} (_ : PrimitiveEquivalent F G)
  : fallbackCore (.primitive F) (.primitive G)
| unknown (A : PrimitiveValue) : fallbackCore A .unknown

instance : PolySystem PrimitiveValue where
  fallbackCore := fallbackCore

instance : PolySystemWithTop PrimitiveValue where
  top := .unknown
  terminal := fun A => PolyCalc.pe_of_fallbackCore (.unknown A)

notation "prim" => PrimitiveValue.primitive

instance : Add PrimitiveValue where add
| prim F, prim G  => prim (F + G)
| _, _            => unknown

instance : Neg PrimitiveValue where neg
| prim F  => prim (-F)
| unknown => unknown

instance : Sub PrimitiveValue := ⟨(· + -·)⟩

instance : SMul ℝ PrimitiveValue where smul k
| prim F  => prim (k • F)
| unknown => unknown

lemma primitive_polyEq_iff {F G : ℝ → ℝ}
  : prim F =. prim G ↔ PrimitiveEquivalent F G
:= by
  constructor
  · intro h
    generalize hG : prim G = B at h
    induction h generalizing G with
    | refl =>
      cases hG
      rfl
    | @tail A B _ step ih =>
      cases step with
      | core hc =>
        cases hG
        exact (ih rfl).trans hc
      | «unknown» => cases hG
  · exact fun h => PolyCalc.pe_of_fallbackCore (.core h)

theorem unknown_not_polyEq_primitive (F : ℝ → ℝ)
  : ¬ unknown =. prim F
:= by
  intro h
  have h_unknown : ∀ {B : PrimitiveValue}, unknown =. B → B = unknown := by
    intro B h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      cases step with
      | core => trivial
      | «unknown» => rfl
  cases h_unknown h

end PrimitiveValue

open Classical in
noncomputable def PrimitiveExpr (f' : ℝ → ℝ) : PrimitiveValue :=
  if h : ∃ f : ℝ → ℝ, ∃ A : Set ℝ, A.Countable ∧ ∀ x ∉ A, D f x = the (f' x)
    then prim (choose h)
  else unknown

notation "∫" => PrimitiveExpr

namespace PrimitiveExpr

open Classical in
theorem spec {f' f : ℝ → ℝ}
  : ∫ f' =. prim f ↔ ∃ A : Set ℝ, A.Countable ∧ ∀ x ∉ A, D f x = the (f' x)
:= by
  unfold PrimitiveExpr
  split
  · rename_i h
    obtain ⟨s, hsc, hs⟩ := choose_spec h
    rw [PrimitiveValue.primitive_polyEq_iff]
    constructor
    · rintro ⟨t, htc, ht⟩
      refine ⟨s ∪ t, hsc.union htc, fun x hx => ?_⟩
      have hx' : x ∉ s ∧ x ∉ t := by simpa only [Set.mem_union, not_or] using hx
      change_to =.
      calc
        _ = D (choose h - (choose h - f)) x := congrArg (D · x) (by ring_nf)
        _ =. D (choose h) x - D (choose h - f) x := by deriv_sub
        _ = the (f' x) := by rw [hs x hx'.1, ht x hx'.2]; expr_simp; ring_nf
    · rintro ⟨t, htc, ht⟩
      refine ⟨s ∪ t, hsc.union htc, fun x hx => ?_⟩
      have hx' : x ∉ s ∧ x ∉ t := by simpa only [Set.mem_union, not_or] using hx
      change_to =.
      calc
        _ =. D (choose h) x - D f x := by deriv_sub
        _ = the 0 := by rw [hs x hx'.1, ht x hx'.2]; expr_simp; ring_nf
  · rename_i h
    constructor
    · intro hp
      exact (PrimitiveValue.unknown_not_polyEq_primitive f hp).elim
    · intro hs
      exact (h ⟨f, hs⟩).elim

/-- Compatibility with proofs using finitely many exceptions. -/
theorem of_finite {f' f : ℝ → ℝ} {s : Finset ℝ}
  : (∀ x ∉ s, D f x = the (f' x)) → ∫ f' =. prim f
:= fun h => spec.mpr ⟨s, s.countable_toSet, h⟩

/-- Composition must control the preimage of actual derivative failures,
not merely the size of the exceptional set in the outer variable. -/
def _root_.CountableDerivativePreimage (F f G : ℝ → ℝ) : Prop :=
  {x | ¬ (D F (G x) = the (f (G x)))}.Countable

/-- Primitive expressions use total maps, so their zero conditions cover all of `ℝ`. -/
theorem countableZeros_of_ne {F : ℝ → ℝ} (h : ∀ x, F x ≠ 0) :
    (total F).CountableZeros :=
  RFunction.CountableZeros.of_ne fun x _ => h x

theorem countableZeros_of_injective {F : ℝ → ℝ} (h : Function.Injective F) :
    (total F).CountableZeros := RFunction.CountableZeros.of_injective h

theorem countableDerivativePreimage_of_deriv {F f G : ℝ → ℝ}
    (h : ∀ x, D F (G x) = the (f (G x))) : CountableDerivativePreimage F f G := by
  have he : {x | ¬ (D F (G x) = the (f (G x)))} = ∅ := by grind
  simpa only [CountableDerivativePreimage, he] using
    (Set.countable_empty : (∅ : Set ℝ).Countable)

theorem countableDerivativePreimage_of_injective {F f G : ℝ → ℝ}
    (hF : ∫ f =. prim F) (hG : Function.Injective G) :
    CountableDerivativePreimage F f G := by
  classical
  obtain ⟨s, hsc, hs⟩ := spec.mp hF
  apply (hsc.preimage hG).mono
  intro x hx
  by_contra hn
  exact hx (hs (G x) hn)

theorem CongrOutside {f g F : ℝ → ℝ} {s : Set ℝ} (hsc : s.Countable)
    (hfg : ∀ x ∉ s, f x = g x) (hg : ∫ g =. prim F) : ∫ f =. prim F := by
  obtain ⟨t, htc, ht⟩ := spec.mp hg
  refine spec.mpr ⟨s ∪ t, hsc.union htc, fun x hx => ?_⟩
  have hx' : x ∉ s ∧ x ∉ t := by simpa only [Set.mem_union, not_or] using hx
  rw [hfg x hx'.1]
  exact ht x hx'.2

end PrimitiveExpr
