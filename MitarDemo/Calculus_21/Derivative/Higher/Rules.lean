/-
    «Calculus_21».Derivative.Higher.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Derivative.Defs
import «Calculus_21».Limit.Rules


theorem NthDeriv.smul
  : NthDeriv n F x₀ D₁ → NthDeriv n (k • F) x₀ (k * D₁)
:= sorry

theorem NthDeriv.add
  : NthDeriv n F x₀ D₁ → NthDeriv n G x₀ D₂ → NthDeriv n (F + G) x₀ (D₁ + D₂)
:= sorry

theorem NthDeriv.neg
  : NthDeriv n F x₀ D₁ → NthDeriv n (-F) x₀ (-D₁)
:= sorry

theorem NthDeriv.sub
  : NthDeriv n F x₀ D₁ → NthDeriv n G x₀ D₂ → NthDeriv n (F - G) x₀ (D₁ - D₂)
:= sorry
