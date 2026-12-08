/-
    «Calculus_21».Prelude.Nbhd
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Init


namespace Calculus_21

#page title "Neighborhood"

/-- The open neighborhood of `x₀` with radius `δ`. -/
@[reducible]
#page def Nbho (x₀ δ : ℝ) : Set ℝ := {x | x₀ - δ < x ∧ x < x₀ + δ}

decl_info Nbho {
  names := [ zh => "（开）邻域" ; en => "(open) neighborhood" ],
  templates := [
    "N_()" => template%:95 ${ r"N_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "N(,)" => template%:95 ${ r"N\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "U_()" => template%:95 ${ r"U_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "U(,)" => template%:95 ${ r"U\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "nbhd" | zh =>
      template% { arg(0) "以" arg(1) "为半径的邻域" }
    "nbhd" | en =>
      template% { "the neighborhood of" arg(0) "with radius" arg(1) }
  ]
}

/-- The deleted neighborhood of `x₀` with radius `δ`. -/
@[reducible]
#page def Nbhd (x₀ δ : ℝ) : Set ℝ := {x | (x₀ - δ) < x ∧ x < (x₀ + δ) ∧ x ≠ x₀}

decl_info Nbhd {
  names := [ zh => "去心邻域" ; en => "deleted neighborhood" ],
  templates := [
    "ringN_()" => template%:95 ${ r"\mathring N_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "ringN(,)" => template%:95 ${ r"\mathring N\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "ringU_()" => template%:95 ${ r"\mathring U_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "ringU(,)" => template%:95 ${ r"\mathring U\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "N*_()" => template%:95 ${ r"N^*_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "N*(,)" => template%:95 ${ r"N^*\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "U*_()" => template%:95 ${ r"U^*_{" arg!(1) r"}\left(" arg!(0) r"\right)" }$
    "U*(,)" => template%:95 ${ r"U^*\left(" arg(0) r"\,,\," arg(1) r"\right)" }$
    "deleted-nbhd" | zh =>
      template% { arg(0) "以" arg(1) "为半径的去心邻域" }
    "deleted-nbhd" | en =>
      template% { "the deleted neighborhood of" arg(0) "with radius" arg(1) }
  ]
}

section
variable {x₀ δ : ℝ}

#page lemma mem_Nbho
  : ∀ x, x ∈ Nbho x₀ δ ↔ x₀ - δ < x ∧ x < x₀ + δ
:= by grind

theorem_info mem_Nbho {
  names := [
    zh => "开邻域的等价表述"
    en => "open neighborhood's equivalent formulation"
  ]
}

#page lemma mem_Nbhd
  : ∀ x, x ∈ Nbhd x₀ δ ↔ x₀ - δ < x ∧ x < x₀ + δ ∧ x ≠ x₀
:= by grind

theorem_info mem_Nbhd {
  names := [
    zh => "去心邻域的等价表述"
    en => "deleted neighborhood's equivalent formulation"
  ]
}

#page lemma Nbhd_subset_Nbho
  : Nbhd x₀ δ ⊆ Nbho x₀ δ
:= by grind

theorem_info Nbhd_subset_Nbho {
  names := [
    zh => "去心邻域包含于开邻域"
    en => "containment of a deleted neighborhood in an open neighborhood"
  ]
}

#page lemma mem_Nbho_abs
  : ∀ x, x ∈ Nbho x₀ δ ↔ |x - x₀| < δ
:= by grind

theorem_info mem_Nbho_abs {
  names := [
    zh => "开邻域的绝对值等价表述"
    en => "open neighborhood's equivalent formulation by absolute value"
  ]
}

end

end Calculus_21
