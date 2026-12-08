/-
    «Calculus_21».Limit.Infinitesimal.Expr.GCongr
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».Limit.Infinitesimal.Expr.Init

open AsymptoticValue
variable {a : ℝ} {A A' B B' : AsymptoticValue a}

@[gcongr]
private theorem add_congr
  : A =. A' → B =. B' → A + B =. A' + B'
:= by
  intro hA hB
  apply pe_iff_sem_subset.mpr
  rintro r ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, pe_iff_sem_subset.mp hA hf, g, pe_iff_sem_subset.mp hB hg, rfl⟩

@[gcongr]
private theorem neg_congr
  : A =. A' → -A =. -A'
:= by
  intro h
  apply pe_iff_sem_subset.mpr
  rintro r ⟨f, hf, rfl⟩
  exact ⟨f, pe_iff_sem_subset.mp h hf, rfl⟩

@[gcongr]
private theorem sub_congr
  : A =. A' → B =. B' → A - B =. A' - B'
:= (add_congr · <| neg_congr ·)

@[gcongr]
private theorem mul_congr
  : A =. A' → B =. B' → A * B =. A' * B'
:= by
  intro hA hB
  apply pe_iff_sem_subset.mpr
  rintro r ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, pe_iff_sem_subset.mp hA hf, g, pe_iff_sem_subset.mp hB hg, rfl⟩

@[gcongr]
private theorem div_congr
  : A =. A' → B =. B' → A / B =. A' / B'
:= by
  intro hA hB
  apply pe_iff_sem_subset.mpr
  rintro r ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, pe_iff_sem_subset.mp hA hf, g, pe_iff_sem_subset.mp hB hg, rfl⟩

@[gcongr]
private theorem pow_congr {n : ℕ}
  : A =. A' → A ^ n =. A' ^ n
:= by
  intro h
  induction n with
  | zero => rfl
  | succ n ih => exact mul_congr h ih

@[gcongr]
private theorem smul_congr (k : ℝ)
  : A =. A' → k • A =. k • A'
:= mul_congr (by rfl)
