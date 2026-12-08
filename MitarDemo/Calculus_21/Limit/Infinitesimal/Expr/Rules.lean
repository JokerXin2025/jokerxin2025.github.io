/-
    «Calculus_21».Limit.Infinitesimal.Expr.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.Expr.GCongr

-- TODO : Create a new test file to check these theorems' true type.

namespace AsymptoticExprRule
variable {𝕒 k : ℝ} {f g h : ℝ → ℝ}

theorem princ_split_add
  : asy_at 𝕒 => princ (f + g) =. f + g
:= sorry

theorem princ_split_neg
  : asy_at 𝕒 => princ (-f) =. -f
:= sorry

theorem princ_split_sub
  : asy_at 𝕒 => princ (f - g) =. f - g
:= sorry

theorem princ_split_mul
  : asy_at 𝕒 => princ (f * g) =. f * g
:= sorry

theorem princ_split_div
  : asy_at 𝕒 => princ (f / g) =. f / g
:= sorry

theorem littleO_zero
  : asy_at 𝕒 => princ 0 =. o(f)
:= sorry

theorem littleO_neg
  : asy_at 𝕒 => - o(f) =. o(f)
:= sorry

theorem littleO_smul
  : asy_at 𝕒 => k • o(f) =. o(f)
:= sorry

theorem littleO_addSelf
  : asy_at 𝕒 => o(f) + o(f) =. o(f)
:= sorry

theorem littleO_subSelf
  : asy_at 𝕒 => o(f) - o(f) =. o(f)
:= sorry

theorem littleO_add_littleO
    (h_pos : ∃ δ > 0, ∀ x ∈ Nbhd 𝕒 δ, f x ≥ 0 ∧ g x ≥ 0)
  : asy_at 𝕒 => o(f) + o(g) =. o(f + g)
:= sorry

theorem littleO_add!_littleO
  : asy_at 𝕒 => o(f) + o(g) =. o(fun x ↦ |f x| + |g x|)
:= sorry

theorem littleO_mul_littleO
  : asy_at 𝕒 => o(f) * o(g) =. o(f * g)
:= sorry

theorem littleO_npow {n : ℕ} (h_n : n > 0)
  : asy_at 𝕒 => o(f) ^ n =. o(f ^ n)
:= sorry

theorem princ_mul_littleO
  : asy_at 𝕒 => f * o(g) =. o(f * g)
:= sorry

theorem littleO_mul_princ
  : asy_at 𝕒 => o(f) * g =. o(f * g)
:= sorry

theorem littleO_div_princ
  : asy_at 𝕒 => o(f) / g =. o(f / g)
:= sorry

theorem littleO_transform
  : asy_at 𝕒 => princ f =. O(g) → o(f) =. o(g)
:= sorry

theorem littleO_absorbAdd
  : asy_at 𝕒 => princ f =. o(g) → o(f) + o(g) =. o(g)
:= sorry

theorem littleO_absorbAdd'
  : asy_at 𝕒 => princ f =. o(g) → o(f) + o(g) =. o(g)
:= sorry

theorem littleO_transpose
  : asy_at 𝕒 => princ f =. g + o(h) ↔ princ (f - g) =. o(h)
:= sorry

theorem bigO_zero
  : asy_at 𝕒 => princ 0 =. O(f)
:= sorry

theorem bigO_self
  : asy_at 𝕒 => princ f =. O(f)
:= sorry

theorem bigO_neg
  : asy_at 𝕒 => - O(f) =. O(f)
:= sorry

theorem bigO_smul
  : asy_at 𝕒 => k • O(f) =. O(f)
:= sorry

theorem bigO_addSelf
  : asy_at 𝕒 => O(f) + O(f) =. O(f)
:= sorry

theorem bigO_subSelf
  : asy_at 𝕒 => O(f) - O(f) =. O(f)
:= sorry

theorem bigO_add_bigO
    (h_pos : ∃ δ > 0, ∀ x ∈ Nbhd 𝕒 δ, f x ≥ 0 ∧ g x ≥ 0)
  : asy_at 𝕒 => O(f) + O(g) =. O(f + g)
:= sorry

theorem bigO_add!_bigO
  : asy_at 𝕒 => O(f) + O(g) =. O(fun x ↦ |f x| + |g x|)
:= sorry

theorem bigO_mul_bigO
  : asy_at 𝕒 => O(f) * O(g) =. O(f * g)
:= sorry

theorem bigO_npow {n : ℕ}
  : asy_at 𝕒 => O(f) ^ n =. O(f ^ n)
:= sorry

theorem princ_mul_bigO
  : asy_at 𝕒 => f * O(g) =. O(f * g)
:= sorry

theorem bigO_mul_princ
  : asy_at 𝕒 => O(f) * g =. O(f * g)
:= sorry

theorem bigO_div_princ
  : asy_at 𝕒 => O(f) / g =. O(f / g)
:= sorry

theorem bigO_transform
  : asy_at 𝕒 => princ f =. O(g) → O(f) =. O(g)
:= sorry

theorem littleO_weaken
  : asy_at 𝕒 => o(f) =. O(f)
:= sorry

theorem bigO_strengthen
  : asy_at 𝕒 => princ f =. o(g) → O(f) =. o(g)
:= sorry

theorem littleO_mul_bigO
  : asy_at 𝕒 => o(f) * O(g) =. o(f * g)
:= sorry

theorem bigO_mul_littleO
  : asy_at 𝕒 => O(f) * o(g) =. o(f * g)
:= sorry

theorem bounded_mul_littleO
  : asy_at 𝕒 => O(1) * o(f) =. o(f)
:= sorry

end AsymptoticExprRule
