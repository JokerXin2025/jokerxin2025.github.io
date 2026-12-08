/-
    «Calculus_21».Derivative.Derivability
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import Calculus_21.Derivative.Elementary

/-

variable {F G : RFunction} {x₀ k c : ℝ} {n : ℕ}

theorem Derivability.Neg
  : F.isDerivableAt x₀ → (-F).isDerivableAt x₀
:= fun ⟨d, hd⟩ => ⟨-d, hd.neg⟩

theorem Derivability.SMul
  : F.isDerivableAt x₀ → (k • F).isDerivableAt x₀
:= fun ⟨d, hd⟩ => ⟨k * d, hd.smul⟩

theorem Derivability.Add
  : F.isDerivableAt x₀ → G.isDerivableAt x₀ → (F + G).isDerivableAt x₀
:= fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, hd.add he⟩

theorem Derivability.Sub
  : F.isDerivableAt x₀ → G.isDerivableAt x₀ → (F - G).isDerivableAt x₀
:= fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d - e, hd.sub he⟩

theorem Derivability.Mul
  : F.isDerivableAt x₀ → G.isDerivableAt x₀ → (F * G).isDerivableAt x₀
:= fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d * G.map x₀ + F.map x₀ * e, hd.mul he⟩

theorem Derivability.Div
    (h_dom : G.map x₀ ≠ 0)
  : F.isDerivableAt x₀ → G.isDerivableAt x₀ → (F / G).isDerivableAt x₀
:= fun ⟨d, hd⟩ ⟨e, he⟩ =>
  ⟨(d * G.map x₀ - F.map x₀ * e) / G.map x₀ ^ 2, Deriv.div h_dom hd he⟩

theorem Derivability.Inv
    (h_dom : F.map x₀ ≠ 0)
  : F.isDerivableAt x₀ → F⁻¹.isDerivableAt x₀
:= fun ⟨d, hd⟩ => ⟨-d / F.map x₀ ^ 2, hd.inv h_dom⟩

theorem Derivability.MSPow
  : F.isDerivableAt x₀ → (F ^ n).isDerivableAt x₀
:= fun ⟨d, hd⟩ => ⟨n * d * F.map x₀ ^ (n - 1), hd.npow⟩

/-- The outer center must be in the outer domain, even for a constant inner map.
No membership assumption on the inner center is needed. -/
theorem Derivability.Comp
    (h_dom : G.map x₀ ∈ F.domain)
  : F.isDerivableAt (G.map x₀) → G.isDerivableAt x₀ → (F ⊙ G).isDerivableAt x₀
:= fun ⟨d, hd⟩ ⟨e, he⟩ => ⟨d * e, Deriv.comp h_dom hd he⟩

theorem Derivability.Constant
  : (Const c).isDerivableAt x₀
:= ⟨0, Deriv.Constant x₀⟩

theorem Derivability.Identity
  : Ident.isDerivableAt x₀
:= ⟨1, Deriv.Identity x₀⟩
-/
