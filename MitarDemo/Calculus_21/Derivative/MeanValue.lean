/-
    «Calculus_21».Derivative.MeanValue
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Tactics.Continuity
import «Calculus_21».Derivative.Tactics


open Lean Elab Tactic in
script_macro «specialize»
"specialize" h:ident args:ident+ => do
  let app ← `($h $args*)
  `(tactic| specialize $app)

script_info «specialize» {
  template := [
    { lang := zh, tag := "代入", content := "将条件应用于指定的变量" },
    { lang := en, tag := "Specialization",
      content := "Apply the hypothesis to the chosen arguments" }
  ]
}

decl_info RFunction { parameter_template := some "函数 $#self : D_{#self}\\to\\mathbb R$" }

section
variable {Df Dg : RSet} {f : RFunction Df} {g : RFunction Dg} {a b : ℝ}

#page text r#"
= 从极值到中值 <mean-value-intuition>

导数描述的是函数在一点附近的变化。可是，许多问题给出的却是一个区间两端的信息：例如，一辆车在一段路程中的平均速度，和它在某个时刻的瞬时速度之间有什么关系？要回答这样的问题，我们先从一个最简单的情形开始：如果曲线在区间两端回到同一高度，那么它是否必然在中间某处出现水平切线？

在微积分中，内部极值点是寻找水平切线的关键。费马引理正是这一观察的形式化表达：如果函数在一点取得局部最大值或最小值，并且在那里可导，那么导数必须为零。下面的两个结果分别处理最大值和最小值。
"#

theorem fermat_lemma_max {x₀ : Df}
    (h_deriv : f.isDerivableAt x₀)
    (h_max : ∃ δ > 0, ∀ x : Df, ↑x ∈ Nbho x₀ δ → f x ≤ f x₀)
  : Deriv f x₀ 0
:= script
  obtain_exist ⟨L, h_L⟩ := h_deriv
  obtain_exist ⟨δ, h_δ_pos, h_max⟩ := h_max
  by suffices hzero : L = 0 by simpa [hzero] using h_L
  contra h_L_ne0
  · let q := fun x ↦ (f x - f x₀) / (x - x₀)
    by rcases lt_or_gt_of_ne h_L_ne0 with h_neg | h_pos
    · remark "If L < 0, all sufficiently nearby difference quotients are negative."
      obtain_exist ⟨r, h_r, h_q_neg⟩ := h_L.EventuallyNeg h_neg
      change ∀ x ∈ Nbhd x₀ r, q x < 0 at h_q_neg
      let t := min δ r / 2
      by have h_t_pos : t > 0 := by positivity
      by have h_t_le_δ : t < δ := by grind
      by have h_t_le_r : t < r := by grind
      remark "At a maximum, the left difference quotient is nonnegative."
      infer
        x₀ - t ∈ Nbho x₀ δ => f (x₀ - t) - f x₀ ≤ 0
                              := sub_nonpos.mpr (h_max _ (by grind))
                          => (f (x₀ - t) - f x₀) / (x₀ - t - x₀) ≥ 0
                              := div_nonneg_of_nonpos ?_ (by linarith)
                          => q (x₀ - t) ≥ 0
                              := ?_
      by specialize h_q_neg (x₀ - t) (by grind)
      linarith
    · remark "If L > 0, all sufficiently nearby difference quotients are positive."
      obtain_exist ⟨r, h_r, h_q_pos⟩ := FuncLimit.EventuallyPos h_L h_pos
      change ∀ x ∈ Nbhd x₀ r, q x > 0 at h_q_pos
      let t := min δ r / 2
      by have h_t_pos : t > 0 := by positivity
      by have h_t_le_δ : t < δ := by grind
      by have h_t_le_r : t < r := by grind
      remark "At a maximum, the right difference quotient is nonpositive."
      infer
        x₀ + t ∈ Nbho x₀ δ => f (x₀ + t) - f x₀ ≤ 0
                              := sub_nonpos.mpr (h_max _ (by grind))
                          => (f (x₀ + t) - f x₀) / (x₀ + t - x₀) ≤ 0
                              := div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
                          => q (x₀ + t) ≤ 0
                              := ?_
      by specialize h_q_pos (x₀ + t) (by grind)
      linarith

theorem_info fermat_lemma_max {
  name := "Fermat's lemma (maximum)",
  tags := ["Deriv", "MeanValue", "Fermat"]
}

theorem fermat_lemma_min {x₀ : Df}
    (h_deriv : f.isDerivableAt x₀)
    (h_min : ∃ δ > 0, ∀ x : Df, ↑x ∈ Nbho x₀ δ → f x ≥ f x₀)
  : Deriv f x₀ 0
:= script
  obtain_exist ⟨L, h_L⟩ := h_deriv
  obtain_exist ⟨δ, h_δ_pos, h_min⟩ := h_min
  by suffices hzero : L = 0 by simpa [hzero] using h_L
  contra h_L_ne0
  · let q := fun x ↦ (f x - f x₀) / (x - x₀)
    by rcases lt_or_gt_of_ne h_L_ne0 with h_neg | h_pos
    · remark "If L < 0, all sufficiently nearby difference quotients are negative."
      obtain_exist ⟨r, h_r, h_q_neg⟩ := h_L.EventuallyNeg h_neg
      change ∀ x ∈ Nbhd x₀ r, q x < 0 at h_q_neg
      let t := min δ r / 2
      by have h_t : t > 0 := by positivity
      by have h_t_le_δ : t < δ := by grind
      by have h_t_le_r : t < r := by grind
      remark "At a minimum, the right difference quotient is nonnegative."
      infer
        x₀ + t ∈ Nbho x₀ δ => f (x₀ + t) - f x₀ ≥ 0
                              := sub_nonneg.mpr (h_min _ (by grind))
                          => (f (x₀ + t) - f x₀) / (x₀ + t - x₀) ≥ 0
                              := div_nonneg ?_ (by linarith)
                          => q (x₀ + t) ≥ 0
                              := ?_
      by specialize h_q_neg (x₀ + t) (by grind)
      linarith
    · remark "If L > 0, all sufficiently nearby difference quotients are positive."
      obtain_exist ⟨r, h_r, h_q_pos⟩ := FuncLimit.EventuallyPos h_L h_pos
      change ∀ x ∈ Nbhd x₀ r, q x > 0 at h_q_pos
      let t := min δ r / 2
      by have h_t : t > 0 := by positivity
      by have h_t_le_δ : t < δ := by grind
      by have h_t_le_r : t < r := by grind
      remark "At a minimum, the left difference quotient is nonpositive."
      infer
        x₀ - t ∈ Nbho x₀ δ => f (x₀ - t) - f x₀ ≥ 0
                              := sub_nonneg.mpr (h_min _ (by grind))
                          => (f (x₀ - t) - f x₀) / (x₀ - t - x₀) ≤ 0
                              := div_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
                          => q (x₀ - t) ≤ 0
                              := ?_
      by specialize h_q_pos (x₀ - t) (by grind)
      linarith

theorem_info fermat_lemma_min {
  name := "Fermat's lemma (minimum)",
  tags := ["Deriv", "MeanValue", "Fermat"]
}

#page text r#"
费马引理告诉我们，曲线在内部极值处会暂时变得“平坦”。如果一条连续曲线的两个端点恰好等高，那么它从一个端点走到另一个端点的过程中，必然先达到某个最大值或最小值；只要这个极值点落在区间内部，费马引理就给出一条水平切线。这就是罗尔定理背后的几何图景。

换句话说，罗尔定理把端点条件 $f(a)=f(b)$ 转化成了一个关于导数的结论：在 $(a,b)$ 中存在一点 $ξ$，使 $f'(ξ)=0$。它是中值定理体系的第一座桥梁——先从“端点位移为零”得到“某一时刻速度为零”。
"#

#page theorem rolle_meanvalue
    (h_a_lt_b : a < b)
    (h_dom : Icc a b ⊆ Df)
    (h_eq : f ⟨a, by grind⟩ = f ⟨b, by grind⟩)
    (h_cont : F.isContinuousInIcc a b)
    (h_deriv : ∀ x ∈ Ioo a b, F.isDerivableAt x)
  : ∃ ξ ∈ Ioo a b, Deriv F ξ 0
:= script
  remark "An interior extremum has zero derivative by Fermat's lemma."
  by suffices h_extremum : ∃ c ∈ Ioo a b,
      F.isMaximumPointOn (Icc a b) c ∨ F.isMinimumPointOn (Icc a b) c by
    obtain ⟨c, hc, h_extremum⟩ := h_extremum
    let δ := min (c - a) (b - c)
    have h_δ : δ > 0 := lt_min (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)
    have h_near : Nbho c δ ⊆ Icc a b := by grind
    rcases h_extremum with h_max | h_min
    · refine ⟨c, hc, fermat_lemma_max (h_deriv c hc) ?_⟩
      script_exists δ with h_δ
      intro x hx
      exact h_max x (h_near hx)
    · refine ⟨c, hc, fermat_lemma_min (h_deriv c hc) ?_⟩
      script_exists δ with h_δ
      intro x hx
      exact h_min x (h_near hx)
  obtain_exist ⟨m, h_m, h_min⟩ := Min_Existence h_a_lt_b h_cont
  obtain_exist ⟨M, h_M, h_max⟩ := Max_Existence h_a_lt_b h_cont
  cases_on m ∈ Ioo a b
  · exists m with by assumption
    right
    exact h_min
  cases_on M ∈ Ioo a b
  · exists M with by assumption
    left
    exact h_max
  remark "Otherwise both extrema occur at endpoints, where the values agree."
  by have endpoint (c : ℝ) (hc : c ∈ Icc a b) (hn : c ∉ Ioo a b) : c = a ∨ c = b := by
    script_unpack_and ⟨ha, hb⟩ := hc
    script_contra h
    push Not at h
    exact hn ⟨lt_of_le_of_ne ha (Ne.symm h.1), lt_of_le_of_ne hb h.2⟩
  by have h_m_value : f a = f m := by
    rcases endpoint m h_m (by assumption) with rfl | rfl
    · rfl
    · assumption
  by have h_M_value : f a = f M := by
    rcases endpoint M h_M (by assumption) with rfl | rfl
    · rfl
    · assumption
  remark "The minimum and maximum both equal f a, so f is constant on the interval."
  by have h_const : ∀ x ∈ Icc a b, f x = f a := by
    intro x hx
    have h_lower : f m ≤ f x := h_min x hx
    have h_upper : f x ≤ f M := h_max x hx
    rw [← h_m_value] at h_lower
    rw [← h_M_value] at h_upper
    apply le_antisymm h_upper h_lower
  let c := (a + b) / 2
  exists c with by grind
  left
  intro x h_x
  rw [h_const x h_x, h_const c (by grind)]

theorem_info rolle_meanvalue {
  name := "Rolle's mean value theorem",
  tags := ["Deriv", "MeanValue", "Rolle"]
}

#page text r#"
罗尔定理处理的是平均变化率为零的特殊情形。若两个端点不再等高，只要把连接端点的直线斜率记为

$$
k=\frac{f(b)-f(a)}{b-a},
$$

并从原函数中减去这条直线，就得到一个在两端取相同值的新函数。对这个新函数应用罗尔定理，便能找到一个内部点，使原函数的导数恰好等于 $k$。这就产生了拉格朗日中值定理：区间的平均变化率，必定在某个瞬间被真实地实现。
"#

#page theorem lagrange_meanvalue
    (h_a_lt_b : a < b)
    (h_dom : Icc a b ⊆ Df)
    (h_cont : F.isContinuousInIcc a b)
    (h_deriv : ∀ x ∈ Ioo a b, F.isDerivableAt x)
  : ∃ ξ ∈ Ioo a b,
      (F.map b - F.map a) / (b - a) = (Diff F).map ξ
:= script
  let H := F - ((f b - f a) / (b - a)) • Ident
  let h := H.map
  let k := (f b - f a) / (b - a)
  claim h_H_deriv : ∀ x ∈ Ioo a b, Deriv H x (f' x - k)
  | proof =>
    intro x h_x
    use_expr
    | expr =>
      change_to =.
      calc
        D h x  =. D f x - D (k * ·) x
                  := by deriv_sub
        _      =  D f x - the k
                  := by deriv_calc
        _      =  the (f' x - k)
                  := by rw [h_deriv x h_x |>.toDeriv.toDerivExpr]; expr_simp
    | side =>
      claim h_H_cont : H.isContinuousAt x
      | proof => infer_continuity
      exact_proj h_H_cont
  claim_exist ⟨ξ, h_ξ, h_zero⟩ : ∃ ξ ∈ Ioo a b, Deriv H ξ 0
  | proof =>
    apply rolle_meanvalue
    · assumption
    · intro x h_x
      split_and
      · grind
      · tauto_set
    · infer
        b - a ≠ 0  => (f b - f a) / (b - a) * (b - a) = f b - f a
                      := div_mul_cancel₀ _ (by positivity)
                   => f a - k * a = f b - k * b
                      := by linarith
                   => h a = h b
                      := ?_
    · infer_continuity
    · infer_derivability
  exists ξ with h_ξ
  infer
    Deriv H ξ (f' ξ - k) => f' ξ - k = 0
                            := (h_H_deriv ξ h_ξ).unique h_zero
                         => (f b - f a) / (b - a) = f' ξ
                            := (sub_eq_zero.mp ?_).symm

theorem_info lagrange_meanvalue {
  name := "Lagrange's mean value theorem",
  tags := ["Deriv", "MeanValue", "Lagrange"]
}

#page text r#"
拉格朗日定理的结论看起来抽象，但它的几何意义非常直接：端点之间的割线，和曲线上某一点的切线平行。下面以 $f(x)=x^2$ 在 $[-1,2]$ 上为例。端点割线的斜率是

$$
\frac{f(2)-f(-1)}{2-(-1)}=1.
$$

另一方面，$f'(x)=2x$，因此在 $x=\frac12$ 处，切线斜率也等于 $1$。图中红色切线正好与灰色虚线割线平行；这个具体例子把“平均速度等于某一时刻的瞬时速度”可视化了。
"#

#page latex (
  title := "拉格朗日中值定理的几何直观：f(x)=x^2",
  label := "mean-value-x-squared"
) r#"
  \begin{tikzpicture}[x=1.25cm,y=0.72cm]
    \draw[->] (-1.35,0) -- (2.3,0) node[right] {$x$};
    \draw[->] (0,-0.15) -- (0,5.25) node[above] {$y$};
    \draw[very thick,blue,domain=-1.2:2.15,samples=100]
      plot (\x,{\x*\x}) node[right] {$f(x)=x^2$};
    \draw[thick,gray,dashed] (-1,1) -- (2,4)
      node[pos=0.58,above right] {secant};
    \draw[thick,red] (-1.1,-0.85) -- (2.15,2.4)
      node[pos=0.78,above] {tangent at $x=\frac12$};
    \fill[black] (-1,1) circle (2pt) node[above left] {$(-1,1)$};
    \fill[black] (2,4) circle (2pt) node[above right] {$(2,4)$};
    \fill[red] (0.5,0.25) circle (2.5pt)
      node[below right] {$\left(\frac12,\frac14\right)$};
    \draw[<->] (-1,-0.35) -- (2,-0.35)
      node[midway,below] {$b-a=3$};
    \node[align=left,anchor=north west] at (-1.3,5.15)
      {$\displaystyle\frac{f(2)-f(-1)}{2-(-1)}=1$\\
       $\displaystyle f'\!\left(\frac12\right)=1$};
  \end{tikzpicture}
"#

#page text r#"
拉格朗日定理只涉及一个函数，却已经揭示了“比较变化率”的核心思想。若我们希望同时比较两个函数的变化，例如把 $f$ 的变化量与 $g$ 的变化量相互衡量，就需要把一条直线替换成由 $g$ 控制的参数化变化。柯西中值定理正是这一推广：它把拉格朗日定理中的普通斜率，提升为两个函数导数之间的比较。
"#

#page theorem cauchy_meanvalue
    (h_a_lt_b : a < b)
    (h_dom : Icc a b ⊆ F.domain ∩ G.domain)
    (h_F_cont : F.isContinuousInIcc a b)
    (h_G_cont : G.isContinuousInIcc a b)
    (h_F_deriv : ∀ x ∈ Ioo a b, F.isDerivableAt x)
    (h_G_deriv : ∀ x ∈ Ioo a b, G.isDerivableAt x)
  : ∃ ξ ∈ Ioo a b,
      (Diff F).map ξ * (G.map b - G.map a) = (Diff G).map ξ * (F.map b - F.map a)
:= script
  let H := (g b - g a) • F - (f b - f a) • G
  let h := H.map
  claim h_H_deriv : ∀ x ∈ Ioo a b,
      Deriv H x (f' x * (g b - g a) - g' x * (f b - f a))
  | proof =>
    intro x h_x
    use_expr
    | expr =>
      change_to =.
      calc
        D h x  =. D ((g b - g a) • f) x - D ((f b - f a) • g) x
                  := by deriv_sub
        _      =. the (g b - g a) * D f x - the (f b - f a) * D g x
                  := by deriv_smul
        _      =  the ((g b - g a) * f' x - (f b - f a) * g' x)
                  := by
                    rw [h_F_deriv x h_x |>.toDeriv.toDerivExpr]
                    rw [h_G_deriv x h_x |>.toDeriv.toDerivExpr]
                    expr_simp
        _      =  the (f' x * (g b - g a) - g' x * (f b - f a))
                  := by ring_nf
    | side =>
      claim h_H_cont : H.isContinuousAt x
      | proof => infer_continuity
      exact_proj h_H_cont
  claim_exist ⟨ξ, h_ξ, h_zero⟩ : ∃ ξ ∈ Ioo a b, Deriv H ξ 0
  | proof =>
    apply rolle_meanvalue
    · assumption
    · assumption
    · change (g b - g a) * f a - (f b - f a) * g a
        = (g b - g a) * f b - (f b - f a) * g b
      grind
    · infer_continuity
    · infer_derivability
  exists ξ with h_ξ
  infer
        Deriv H ξ (f' ξ * (g b - g a) - g' ξ * (f b - f a))
     => f' ξ * (g b - g a) - g' ξ * (f b - f a) = 0
        := (h_H_deriv ξ h_ξ).unique h_zero
     => f' ξ * (g b - g a) = g' ξ * (f b - f a)
        := sub_eq_zero.mp ?_

theorem_info cauchy_meanvalue {
  name := "Cauchy's mean value theorem (product form)",
  tags := ["Deriv", "MeanValue", "Cauchy"]
}

#page theorem cauchy_meanvalue'
    (h_a_lt_b : a < b)
    (h_dom : Icc a b ⊆ F.domain ∩ G.domain)
    (h_G'_ne_0 : ∀ x ∈ (Diff G).domain, (Diff G).map x ≠ 0)
    (h_F_cont : F.isContinuousInIcc a b)
    (h_G_cont : G.isContinuousInIcc a b)
    (h_F_deriv : ∀ x ∈ Ioo a b, F.isDerivableAt x)
    (h_G_deriv : ∀ x ∈ Ioo a b, G.isDerivableAt x)
  : ∃ ξ ∈ Ioo a b,
      (F.map b - F.map a) / (G.map b - G.map a) = (Diff F).map ξ / (Diff G).map ξ
:= script
  claim hG_ne : g b - g a ≠ 0
  | proof =>
    contra h_eq
    | proof =>
      claim_exist ⟨ξ, hξ, hzero⟩ : ∃ ξ ∈ Ioo a b, Deriv G ξ 0
      | proof =>
        apply rolle_meanvalue
        · assumption
        · grind
        · grind
        · assumption
        · assumption
      by specialize h_G'_ne_0 ξ (h_G_deriv ξ hξ)
      infer
        ξ ∈ Ioo a b  => G.isDerivableAt ξ
                        := h_G_deriv ξ hξ
                    => Deriv G ξ (g' ξ)
                        := (?_).toDeriv
                    => g' ξ = 0
                        := (?_).unique hzero
      contradiction
  obtain_exist ⟨ξ, hξ, heq⟩
    := cauchy_meanvalue h_a_lt_b h_dom h_F_cont h_G_cont h_F_deriv h_G_deriv
  exists ξ with hξ
  infer
    ξ ∈ Ioo a b  => G.isDerivableAt ξ
                    := h_G_deriv ξ hξ
                => g' ξ ≠ 0
                    := h_G'_ne_0 ξ ?_
                => f' ξ * (g b - g a) = g' ξ * (f b - f a)
                      → (f b - f a) / (g b - g a) = f' ξ / g' ξ
                    := by intro _; apply (div_eq_div_iff hG_ne this).mpr; linarith
                => (f b - f a) / (g b - g a) = f' ξ / g' ξ
                    := ?_ heq

theorem_info cauchy_meanvalue' {
  name := "Cauchy's mean value theorem (normal form)",
  tags := ["Deriv", "MeanValue", "Cauchy"]
}

end




/-! Display rules used by the mean value theorems and their proofs. -/

decl_info Set.Ioo { concept_info := {
  templates := [{ label := "formula", content := "(#0,#1)" }] } }
decl_info Membership.mem { concept_info := {
  templates := [{ label := "formula", content := "#1\\in #0" }] } }
decl_info Min.min { concept_info := {
  templates := [{ label := "formula", content := "\\min\\{#0,#1\\}" }] } }
operator_info HSMul.hSMul { symbol := "\\cdot", fixity := «infix», precedence := 70,
  associativity := left }
decl_info Nbho { concept_info := {
  templates := [{ label := "formula", content := "U_{#1}(#0)" }] } }
decl_info Ident { concept_info := { auto_arity := false,
  templates := [{ label := "formula", content := "\\operatorname{id}" }] } }
operator_info Diff { symbol := "'", fixity := «postfix», precedence := 90,
  associativity := none }
decl_info RFunction.isDerivableAt { concept_info := {
  templates := [{ label := "formula", content := "#0\\text{ 在 }#1\\text{ 处可导}" }] } }
decl_info RFunction.isContinuousInIcc { concept_info := {
  templates := [{ label := "formula", content := "#0\\text{ 在 }[#1,#2]\\text{ 上连续}" }] } }

/-! Only ordinary script steps receive templates; `by` proofs remain unconfigured. -/
script_info «obtain_exist» {
  template := [
    { lang := zh, tag := "取存在量", content := "存在 ${h₁_after}，使得 ${condition}" },
    { lang := en, tag := "Choose a witness",
      content := "There exists ${h₁_after} such that ${condition}" }
  ]
}
script_info «obtain_exist'» {
  template := [
    { lang := zh, tag := "取存在量",
      content := "存在 ${h₁_after}，使得 ${condition₁} 且 ${condition₂}" },
    { lang := en, tag := "Choose a witness",
      content := "There exists ${h₁_after} such that ${condition₁} and ${condition₂}" }
  ]
}
script_info «change» {
  template := [
    { lang := zh, tag := "改写", content := "将命题改写为 ${equation_before}" },
    { lang := en, tag := "Reformulate",
      content := "Rewrite the proposition as ${equation_before}" }
  ]
}
script_info «intro» {
  template := [
    { lang := zh, tag := "任取", content := "引入待证命题中的变量或假设" },
    { lang := en, tag := "Introduce",
      content := "Introduce the variable or hypothesis" }
  ]
}
script_info «exact» {
  template := [
    { lang := zh, tag := "由已知可得", content := "目标由已有结论直接得到" },
    { lang := en, tag := "Directly",
      content := "The conclusion follows from the established facts" }
  ]
}
script_info «left» {
  template := [
    { lang := zh, tag := "证明前一情形", content := "证明析取命题的左侧" },
    { lang := en, tag := "First alternative",
      content := "Prove the left side of the disjunction" }
  ]
}
script_info «right» {
  template := [
    { lang := zh, tag := "证明后一情形", content := "证明析取命题的右侧" },
    { lang := en, tag := "Second alternative",
      content := "Prove the right side of the disjunction" }
  ]
}
script_info «exact_proj» {
  template := [
    { lang := zh, tag := "提取结论", content := "从 ${value_before} 中提取待证结论" },
    { lang := en, tag := "Extract",
      content := "Extract the desired conclusion from ${value_before}" }
  ]
}

theorem_info fermat_lemma_max { name := "费马引理（极大值）" }
theorem_info fermat_lemma_min { name := "费马引理（极小值）" }
theorem_info rolle_meanvalue { name := "罗尔定理" }
theorem_info lagrange_meanvalue { name := "拉格朗日中值定理" }
theorem_info cauchy_meanvalue { name := "柯西中值定理（乘积形式）" }
theorem_info cauchy_meanvalue' { name := "柯西中值定理（商形式）" }
