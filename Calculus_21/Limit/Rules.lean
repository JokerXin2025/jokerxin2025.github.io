/-
    «Calculus_21».Limit.Rules
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Defs


namespace Calculus_21

/-! # Lemmas -/

section
variable {n : ℕ} {k L₁ L₂ ε : ℝ}

lemma smul_near
    (h_ε : ε > 0)
  : ∃ η > 0, ∀ x : ℝ, x ∈ Nbho L₁ η → k * x ∈ Nbho (k * L₁) ε
:= by
  by_cases h_k : k = 0
  · subst k
    script_exists 1 with by norm_num
    intro x h_x
    rw [mem_Nbho_abs]
    simp only [zero_mul, sub_self, abs_zero]
    assumption
  · script_exists ε / |k| with by positivity
    intro x h_x
    rw [mem_Nbho_abs] at h_x ⊢
    calc
      |k * x - k * L₁|  = |k| * |x - L₁|
                          := by rw [← mul_sub, abs_mul]
      _                 < |k| * (ε / |k|)
                          := by gcongr
      _                 = ε
                          := by grind

lemma neg_near
    (h_ε : ε > 0)
  : ∃ η > 0, ∀ x : ℝ, x ∈ Nbho L₁ η → -x ∈ Nbho (-L₁) ε
:= script
  exists ε with by positivity
  intro x h_x
  rw [mem_Nbho_abs] at h_x ⊢
  calc
    |-x - -L₁|  = |x - L₁|
                  := by grind
    _           < ε
                  := by assumption

lemma add_near
    (h_ε : ε > 0)
  : ∃ η > 0, ∀ x y : ℝ, x ∈ Nbho L₁ η ∧ y ∈ Nbho L₂ η → x + y ∈ Nbho (L₁ + L₂) ε
:= by
  script_exists ε / 2 with by positivity
  intro x y ⟨h_x, h_y⟩
  rw [mem_Nbho_abs] at h_x h_y ⊢
  calc
    |x + y - (L₁ + L₂)| = |x - L₁ + (y - L₂)|
                          := by grind
    _                   ≤ |x - L₁| + |y - L₂|
                          := by grind
    _                   < ε / 2 + ε / 2
                          := by gcongr
    _                   = ε
                          := by grind

lemma mul_near
    (h_ε : ε > 0)
  : ∃ η > 0, ∀ x y : ℝ, x ∈ Nbho L₁ η → y ∈ Nbho L₂ η → x * y ∈ Nbho (L₁ * L₂) ε
:= by
  let C := |L₁| + |L₂| + 2
  script_exists min 1 (ε / C) with by positivity
  intro x y h_x h_y
  rw [mem_Nbho_abs] at h_x ⊢
  have h_η₁ : |x - L₁| < 1 := by grind
  have h_η₂ : |x - L₁| < ε / C := by grind
  have h_η₃ : |y - L₂| < ε / C := by grind
  have h_x_bound : |x| < |L₁| + 1 := by
    calc
      |x| = |x - L₁ + L₁|
            := by grind
      _   ≤ |x - L₁| + |L₁|
            := by grind
      _   < |L₁| + 1
            := by linarith
  calc
    |x * y - L₁ * L₂| = |x * (y - L₂) + L₂ * (x - L₁)|
                        := by grind
    _                 ≤ |x| * |y - L₂| + |L₂| * |x - L₁|
                        := by rw [← abs_mul, ← abs_mul]; grind
    _                 ≤ (|L₁| + 1) * |y - L₂| + |L₂| * |x - L₁|
                        := by gcongr
    _                 ≤ (|L₁| + 1) * (ε / C) + |L₂| * (ε / C)
                        := by gcongr
    _                 = ε * ((|L₁| + |L₂| + 1) / C)
                        := by grind
    _                 < ε
                        := infer
      |L₁| + |L₂| + 1 < C  => (|L₁| + |L₂| + 1) / C < 1
                              := (div_lt_one (by positivity)).mpr (by linarith)
                           => ε * ((|L₁| + |L₂| + 1) / C) < ε
                              := by nlinarith

lemma inv_near
    (h_ε : ε > 0) (h_L₁ : L₁ ≠ 0)
  : ∃ η > 0, ∀ x : ℝ, x ∈ Nbho L₁ η → x ≠ 0 ∧ x⁻¹ ∈ Nbho L₁⁻¹ ε
:= by
  let η := min (|L₁| / 2) (ε * |L₁| ^ 2 / 2)
  script_exists η with by positivity
  intro x h_x
  rw [mem_Nbho_abs] at h_x
  have h_xclose : |x - L₁| < |L₁| / 2 := lt_of_lt_of_le h_x (min_le_left _ _)
  have h_xabs : |L₁| / 2 < |x| := by
    calc
      |L₁| / 2 < |L₁| - |x - L₁| := by linarith
      _ ≤ |x| := by
        have h_rev : |L₁| ≤ |x - L₁| + |x| := by
          calc
            |L₁| = |(L₁ - x) + x| := by ring_nf
            _ ≤ |L₁ - x| + |x| := abs_add_le _ _
            _ = |x - L₁| + |x| := by rw [abs_sub_comm]
        linarith
  have h_x0 : x ≠ 0 := by
    intro h_xzero
    subst x
    simp only [abs_zero] at h_xabs
    grind
  refine ⟨h_x0, ?_⟩
  rw [mem_Nbho_abs]
  have h_xe : |x - L₁| < ε * |L₁| ^ 2 / 2 :=
    lt_of_lt_of_le h_x (min_le_right _ _)
  have h_inv : x⁻¹ - L₁⁻¹ = (L₁ - x) / (x * L₁) := by field
  rw [h_inv, abs_div, abs_mul]
  have h_den : 0 < |x| * |L₁| := by positivity
  apply (div_lt_iff₀ h_den).2
  rw [abs_sub_comm]
  calc
    |x - L₁| < ε * (|L₁| ^ 2 / 2) := by nlinarith [h_xe]
    _ < ε * (|x| * |L₁|) := by
       apply mul_lt_mul_of_pos_left _ h_ε
       have h_Labs : 0 < |L₁| := abs_pos.mpr h_L₁
       nlinarith [mul_lt_mul_of_pos_right h_xabs h_Labs]

lemma pow_near
    (h_ε : ε > 0)
  : ∃ η > 0, ∀ x : ℝ, x ∈ Nbho L₁ η → x ^ n ∈ Nbho (L₁ ^ n) ε
:= by
  induction n generalizing ε with
  | zero =>
      script_exists 1 with by norm_num
      intro x h_x
      rw [mem_Nbho_abs]
      simpa using h_ε
  | succ n ih =>
      obtain ⟨η, h_η, h_mul⟩ := mul_near h_ε
      obtain ⟨δ, h_δ, h_pow⟩ := ih h_η
      script_exists min δ η with lt_min h_δ h_η
      intro x h_x
      have h_xδ : x ∈ Nbho L₁ δ := by
        rw [mem_Nbho_abs] at h_x ⊢
        exact lt_of_lt_of_le h_x (min_le_left _ _)
      have h_xη : x ∈ Nbho L₁ η := by
        rw [mem_Nbho_abs] at h_x ⊢
        exact lt_of_lt_of_le h_x (min_le_right _ _)
      simpa [pow_succ] using h_mul (x ^ n) x (h_pow x h_xδ) h_xη

end


/-! # Limit Calculation Rules -/

section
variable {n : ℕ} {k x₀ L₁ L₂ : ℝ} /-(a b : RSequence)-/ (f g : RFunction)

/-
/-- Scalar Multiplication of RSequence Limit -/
theorem SeqLimit.smul
  : SeqLimit a L₁ → SeqLimit (k •ᵈ a) (k * L₁)
:= sorry
-/

/-- Scalar Multiplication of RFunction Limit -/
theorem FuncLimit.smul
  : FuncLimit f x₀ L₁ → FuncLimit ((k : ℝ') • f) x₀ (k * L₁)
:= sorry

/-- Scalar Multiplication of Left Limit -/
theorem LeftLimit.smul
  : LeftLimit f x₀ L₁ → LeftLimit ((k : ℝ') • f) x₀ (k * L₁)
:= sorry

/-- Scalar Multiplication of Right Limit -/
theorem RightLimit.smul
  : RightLimit f x₀ L₁ → RightLimit ((k : ℝ') • f) x₀ (k * L₁)
:= sorry

/-- Scalar Multiplication of Limit at Positive Infinity -/
theorem PosInftyLimit.smul
  : PosInftyLimit f L₁ → PosInftyLimit ((k : ℝ') • f) (k * L₁)
:= sorry

/-- Scalar Multiplication of Limit at Negative Infinity -/
theorem NegInftyLimit.smul
  : NegInftyLimit f L₁ → NegInftyLimit ((k : ℝ') • f) (k * L₁)
:= sorry

/-- Scalar Multiplication of Limit at Infinity -/
theorem InftyLimit.smul
  : InftyLimit f L₁ → InftyLimit ((k : ℝ') • f) (k * L₁)
:= sorry

/-
/-- Additive Inverse of RSequence Limit -/
theorem SeqLimit.neg
  : SeqLimit a L₁ → SeqLimit (-a) (-L₁)
:= sorry
-/

/-- Additive Inverse of RFunction Limit -/
theorem FuncLimit.neg
  : FuncLimit f x₀ L₁ → FuncLimit (-f) x₀ (-L₁)
:= sorry

/-- Additive Inverse of Left Limit -/
theorem LeftLimit.neg
  : LeftLimit f x₀ L₁ → LeftLimit (-f) x₀ (-L₁)
:= sorry

/-- Additive Inverse of Right Limit -/
theorem RightLimit.neg
  : RightLimit f x₀ L₁ → RightLimit (-f) x₀ (-L₁)
:= sorry

/-- Additive Inverse of Limit at Positive Infinity -/
theorem PosInftyLimit.neg
  : PosInftyLimit f L₁ → PosInftyLimit (-f) (-L₁)
:= sorry

/-- Additive Inverse of Limit at Negative Infinity -/
theorem NegInftyLimit.neg
  : NegInftyLimit f L₁ → NegInftyLimit (-f) (-L₁)
:= sorry

/-- Additive Inverse of Limit at Infinity -/
theorem InftyLimit.neg
  : InftyLimit f L₁ → InftyLimit (-f) (-L₁)
:= sorry

/-
/-- Multiplicative Scalar Power of RSequence Limit -/
theorem SeqLimit.npow
  : SeqLimit a L₁ → SeqLimit (a ^ n) (L₁ ^ n)
:= sorry
-/

/-- Multiplicative Scalar Power of RFunction Limit -/
theorem FuncLimit.npow
  : FuncLimit f x₀ L₁ → FuncLimit (f ^ ↑ₙ n) x₀ (L₁ ^ n)
:= sorry

/-- Multiplicative Scalar Power of Left Limit -/
theorem LeftLimit.npow
  : LeftLimit f x₀ L₁ → LeftLimit (f ^ ↑ₙ n) x₀ (L₁ ^ n)
:= sorry

/-- Multiplicative Scalar Power of Right Limit -/
theorem RightLimit.npow
  : RightLimit f x₀ L₁ → RightLimit (f ^ ↑ₙ n) x₀ (L₁ ^ n)
:= sorry

/-- Multiplicative Scalar Power of Limit at Positive Infinity -/
theorem PosInftyLimit.npow
  : PosInftyLimit f L₁ → PosInftyLimit (f ^ ↑ₙ n) (L₁ ^ n)
:= sorry

/-- Multiplicative Scalar Power of Limit at Negative Infinity -/
theorem NegInftyLimit.npow
  : NegInftyLimit f L₁ → NegInftyLimit (f ^ ↑ₙ n) (L₁ ^ n)
:= sorry

/-- Multiplicative Scalar Power of Limit at Infinity -/
theorem InftyLimit.npow
  : InftyLimit f L₁ → InftyLimit (f ^ ↑ₙ n) (L₁ ^ n)
:= sorry

/-
/-- Multiplicative Inverse of RSequence Limit -/
theorem SeqLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : SeqLimit a L₁ → SeqLimit a⁻¹ L₁⁻¹
-- `A⁻¹.final` is always bounded above by `some (sInf {n | a.map n = 0})`,
-- hence can never be `none`, while `SeqLimit` requires `final = none`.
:= sorry
-/

/-- Multiplicative Inverse of RFunction Limit -/
theorem FuncLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : FuncLimit f x₀ L₁ → FuncLimit f⁻¹ x₀ L₁⁻¹
:= sorry

/-- Multiplicative Inverse of Left Limit -/
theorem LeftLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : LeftLimit f x₀ L₁ → LeftLimit f⁻¹ x₀ L₁⁻¹
:= sorry

/-- Multiplicative Inverse of Right Limit -/
theorem RightLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : RightLimit f x₀ L₁ → RightLimit f⁻¹ x₀ L₁⁻¹
:= sorry

/-- Multiplicative Inverse of Limit at Positive Infinity -/
theorem PosInftyLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : PosInftyLimit f L₁ → PosInftyLimit f⁻¹ L₁⁻¹
:= sorry

/-- Multiplicative Inverse of Limit at Negative Infinity -/
theorem NegInftyLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : NegInftyLimit f L₁ → NegInftyLimit f⁻¹ L₁⁻¹
:= sorry

/-- Multiplicative Inverse of Limit at Infinity -/
theorem InftyLimit.inv
    (h_L₁_ne0 : L₁ ≠ 0)
  : InftyLimit f L₁ → InftyLimit f⁻¹ L₁⁻¹
:= sorry

/-
/-- Addition of RSequence Limit -/
theorem SeqLimit.add
  : SeqLimit a L₁ → SeqLimit b L₂ → SeqLimit (a + b) (L₁ + L₂)
:= sorry
-/

/-- Addition of RFunction Limit -/
theorem FuncLimit.add
  : FuncLimit f x₀ L₁ → FuncLimit g x₀ L₂ → FuncLimit (f + g) x₀ (L₁ + L₂)
:= sorry

/-- Addition of Left Limit -/
theorem LeftLimit.add
  : LeftLimit f x₀ L₁ → LeftLimit g x₀ L₂ → LeftLimit (f + g) x₀ (L₁ + L₂)
:= sorry

/-- Addition of Right Limit -/
theorem RightLimit.add
  : RightLimit f x₀ L₁ → RightLimit g x₀ L₂ → RightLimit (f + g) x₀ (L₁ + L₂)
:= sorry

/-- Addition of Limits at Positive Infinity -/
theorem PosInftyLimit.add
  : PosInftyLimit f L₁ → PosInftyLimit g L₂ → PosInftyLimit (f + g) (L₁ + L₂)
:= sorry

/-- Addition of Limits at Negative Infinity -/
theorem NegInftyLimit.add
  : NegInftyLimit f L₁ → NegInftyLimit g L₂ → NegInftyLimit (f + g) (L₁ + L₂)
:= sorry

/-- Addition of Limits at Infinity -/
theorem InftyLimit.add
  : InftyLimit f L₁ → InftyLimit g L₂ → InftyLimit (f + g) (L₁ + L₂)
:= sorry

/-
/-- Subtraction of RSequence Limit -/
theorem SeqLimit.sub
    (h_A : SeqLimit a L₁) (h_B : SeqLimit b L₂)
  : SeqLimit (a - b) (L₁ - L₂)
:= sorry
-/

/-- Subtraction RFunction Limit -/
theorem FuncLimit.sub
    (h_F : FuncLimit f x₀ L₁) (h_G : FuncLimit g x₀ L₂)
  : FuncLimit (f - g) x₀ (L₁ - L₂)
:= sorry

/-- Subtraction of Left Limit -/
theorem LeftLimit.sub
    (h_F : LeftLimit f x₀ L₁) (h_G : LeftLimit g x₀ L₂)
  : LeftLimit (f - g) x₀ (L₁ - L₂)
:= sorry

/-- Subtraction of Right Limit -/
theorem RightLimit.sub
    (h_F : RightLimit f x₀ L₁) (h_G : RightLimit g x₀ L₂)
  : RightLimit (f - g) x₀ (L₁ - L₂)
:= sorry

/-- Subtraction of Limits at Positive Infinity -/
theorem PosInftyLimit.sub
    (h_F : PosInftyLimit f L₁) (h_G : PosInftyLimit g L₂)
  : PosInftyLimit (f - g) (L₁ - L₂)
:= sorry

/-- Subtraction of Limits at Negative Infinity -/
theorem NegInftyLimit.sub
    (h_F : NegInftyLimit f L₁) (h_G : NegInftyLimit g L₂)
  : NegInftyLimit (f - g) (L₁ - L₂)
:= sorry

/-- Subtraction of Limits at Infinity -/
theorem InftyLimit.sub
    (h_F : InftyLimit f L₁) (h_G : InftyLimit g L₂)
  : InftyLimit (f - g) (L₁ - L₂)
:= sorry

/-
/-- Multiplication of RSequence Limit -/
theorem SeqLimit.mul
    (h_A : SeqLimit a L₁) (h_B : SeqLimit b L₂)
  : SeqLimit (a * b) (L₁ * L₂)
:= sorry
-/

/-- Multiplication of RFunction Limit -/
theorem FuncLimit.mul
  : FuncLimit f x₀ L₁ → FuncLimit g x₀ L₂ → FuncLimit (f * g) x₀ (L₁ * L₂)
:= sorry

/-- Multiplication of Left Limit -/
theorem LeftLimit.mul
  : LeftLimit f x₀ L₁ ∧ LeftLimit g x₀ L₂ → LeftLimit (f * g) x₀ (L₁ * L₂)
:= sorry

/-- Multiplication of Right Limit -/
theorem RightLimit.mul
  : RightLimit f x₀ L₁ ∧ RightLimit g x₀ L₂ → RightLimit (f * g) x₀ (L₁ * L₂)
:= sorry

/-- Multiplication of Limits at Positive Infinity -/
theorem PosInftyLimit.mul
  : PosInftyLimit f L₁ ∧ PosInftyLimit g L₂ → PosInftyLimit (f * g) (L₁ * L₂)
:= sorry

/-- Multiplication of Limits at Negative Infinity -/
theorem NegInftyLimit.mul
  : NegInftyLimit f L₁ ∧ NegInftyLimit g L₂ → NegInftyLimit (f * g) (L₁ * L₂)
:= sorry

/-- Multiplication of Limits at Infinity -/
theorem InftyLimit.mul
  : InftyLimit f L₁ ∧ InftyLimit g L₂ → InftyLimit (f * g) (L₁ * L₂)
:= sorry

/-
/-- Division of RSequence Limit -/
theorem SeqLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_A : SeqLimit a L₁) (h_B : SeqLimit b L₂)
  : SeqLimit (a / b) (L₁ / L₂)
:= sorry
-/

/-- Division of RFunction Limit -/
theorem FuncLimit.div
    (h_F : FuncLimit f x₀ L₁) (h_G : FuncLimit g x₀ L₂)
    (h_L₂_ne0 : L₂ ≠ 0)
  : FuncLimit (f / g) x₀ (L₁ / L₂)
:= sorry

/-- Division of Left Limit -/
theorem LeftLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_F : LeftLimit f x₀ L₁) (h_G : LeftLimit g x₀ L₂)
  : LeftLimit (f / g) x₀ (L₁ / L₂)
:= sorry

/-- Division of Right Limit -/
theorem RightLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_F : RightLimit f x₀ L₁) (h_G : RightLimit g x₀ L₂)
  : RightLimit (f / g) x₀ (L₁ / L₂)
:= sorry

/-- Division of Limits at Positive Infinity -/
theorem PosInftyLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_F : PosInftyLimit f L₁) (h_G : PosInftyLimit g L₂)
  : PosInftyLimit (f / g) (L₁ / L₂)
:= sorry

/-- Division of Limits at Negative Infinity -/
theorem NegInftyLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_F : NegInftyLimit f L₁) (h_G : NegInftyLimit g L₂)
  : NegInftyLimit (f / g) (L₁ / L₂)
:= sorry

/-- Division of Limits at Infinity -/
theorem InftyLimit.div
    (h_L₂_ne0 : L₂ ≠ 0)
    (h_F : InftyLimit f L₁) (h_G : InftyLimit g L₂)
  : InftyLimit (f / g) (L₁ / L₂)
:= sorry

/-
/-- Composition of RFunction Limit -/
theorem FuncLimit.Comp
    (h_Nbhd : ∃ δ > 0, Nbhd x₀ δ ⊆ (f ⊙ g).domain)
    (h_G_ne_u₀ : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, g.map x ≠ u₀)
    (h_u₀ : FuncLimit g x₀ u₀)
    (h_L : FuncLimit f u₀ L₁)
  : FuncLimit (f ⊙ g) x₀ L₁
:= sorry

/-- Squeeze Theorem for RSequence Limit -/
theorem SeqLimit_Squeeze
    (h_A : SeqLimit a L₁) (h_C : SeqLimit C L₁)
    (h_B_inf : b.final = none)
    (h_sqz : ∃ N : ℕ, ∀ n > N, a.map n ≤ b.map n ∧ b.map n ≤ C.map n)
  : SeqLimit b L₁
:= sorry

/-- Squeeze Theorem for RFunction Limit -/
theorem FuncLimit_Squeeze
    (h_F : FuncLimit f x₀ L₁) (h_H : FuncLimit H x₀ L₁)
    (h_G_dom : ∃ δ > 0, Nbhd x₀ δ ⊆ g.domain)
    (h_sqz : ∃ δ > 0, ∀ x ∈ Nbhd x₀ δ, f.map x ≤ g.map x ∧ g.map x ≤ H.map x)
  : FuncLimit g x₀ L₁
:= sorry
-/

end

end Calculus_21
