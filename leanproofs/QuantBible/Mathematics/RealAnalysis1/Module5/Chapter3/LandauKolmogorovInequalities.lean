-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Landau-Kolmogorov Derivative Inequalities
# Markdown Proof: [[Proof of the Landau-Kolmogorov Derivative Inequalities]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Landau-Kolmogorov Inequalities)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block.
  Proposition 1 establishes `|f'(x)| ≤ √(2 M₀ M₂)` on `ℝ`.
  Proposition 2 establishes `|f'(x)| ≤ 2 √(M₀ M₂)` on `[a, b]` with `b - a ≥ 4√(M₀/M₂)`.
  Proposition 3 establishes `M_k ≤ 2^{k(p-k)/2} M₀^{1-k/p} M_p^{k/p}` for `f ∈ C^p(ℝ)`
  given uniform finiteness of the intermediate derivative norms.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 3: Supporting Definitions & Elementary Lemmas

/--
**Right-Sided Taylor Formula of Order 1 with Lagrange Remainder.**
On `[a, b]` with `a < b`, there exists `ξ ∈ (a, b)` such that
`f b = f a + (b - a) * deriv f a + ((b - a)^2 / 2) * deriv (deriv f) ξ`.
-/
private lemma taylor_order1_right
    (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hdiff1 : DifferentiableOn ℝ f (Set.Icc a b))
    (hcont1 : ContinuousOn (deriv f) (Set.Icc a b))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b)) :
    ∃ ξ ∈ Set.Ioo a b,
      f b = f a + (b - a) * deriv f a + (b - a) ^ 2 / 2 * deriv (deriv f) ξ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  set K : ℝ := (f b - f a - (b - a) * deriv f a) / (b - a) ^ 2
  set g : ℝ → ℝ := fun t => f b - f t - (b - t) * deriv f t - K * (b - t) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (((continuousOn_const.sub hdiff1.continuousOn).sub
      ((continuousOn_const.sub continuousOn_id).mul hcont1)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)))
  have hg_eq : g a = g b := by
    have hga : g a = 0 := by
      dsimp [g, K]
      field_simp [hba_ne]
      ring
    have hgb : g b = 0 := by
      dsimp [g]; ring
    rw [hga, hgb]
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero hab hg_cont hg_eq
  refine ⟨ξ, hξ_mem, ?_⟩
  have hξ_ioo : Set.Ioo a b ∈ nhds ξ := isOpen_Ioo.mem_nhds hξ_mem
  have hf_at : HasDerivAt f (deriv f ξ) ξ :=
    (hdiff1.mono Set.Ioo_subset_Icc_self |>.differentiableAt hξ_ioo).hasDerivAt
  have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ :=
    (hdiff2.differentiableAt hξ_ioo).hasDerivAt
  have hsub_at : HasDerivAt (fun t => b - t) (-1) ξ := by
    exact (hasDerivAt_id ξ).const_sub b
  have hprod_at : HasDerivAt (fun t => (b - t) * deriv f t)
      ((-1) * deriv f ξ + (b - ξ) * deriv (deriv f) ξ) ξ :=
    hsub_at.mul hf'_at
  have hpow_at : HasDerivAt (fun t => K * (b - t) ^ 2)
      (K * (2 * (b - ξ) ^ 1 * (-1))) ξ := by
    simpa using (hsub_at.pow 2).const_mul K
  have hg_at : HasDerivAt g
      ((0 - deriv f ξ) - ((-1) * deriv f ξ + (b - ξ) * deriv (deriv f) ξ) -
        (K * (2 * (b - ξ) ^ 1 * (-1)))) ξ :=
    (((hasDerivAt_const ξ (f b)).sub hf_at).sub hprod_at).sub hpow_at
  have hcalc : deriv g ξ = (b - ξ) * (2 * K - deriv (deriv f) ξ) := by
    rw [hg_at.deriv]
    ring
  rw [hcalc] at hξ_deriv
  have hbξ_ne : b - ξ ≠ 0 := (sub_pos.mpr hξ_mem.2).ne'
  have hK_eq : 2 * K = deriv (deriv f) ξ := by
    have := mul_eq_zero.mp hξ_deriv
    rcases this with h | h
    · exact absurd h hbξ_ne
    · linarith
  dsimp [K] at hK_eq
  field_simp [hba_ne] at hK_eq ⊢
  linarith

/--
**Left-Sided Taylor Formula of Order 1 with Lagrange Remainder.**
On `[a, b]` with `a < b`, there exists `ξ ∈ (a, b)` such that
`f a = f b - (b - a) * deriv f b + ((b - a)^2 / 2) * deriv (deriv f) ξ`.
-/
private lemma taylor_order1_left
    (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hdiff1 : DifferentiableOn ℝ f (Set.Icc a b))
    (hcont1 : ContinuousOn (deriv f) (Set.Icc a b))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b)) :
    ∃ ξ ∈ Set.Ioo a b,
      f a = f b - (b - a) * deriv f b + (b - a) ^ 2 / 2 * deriv (deriv f) ξ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  set K : ℝ := (f a - f b + (b - a) * deriv f b) / (b - a) ^ 2
  set g : ℝ → ℝ := fun t => f a - f t - (a - t) * deriv f t - K * (a - t) ^ 2
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine (((continuousOn_const.sub hdiff1.continuousOn).sub
      ((continuousOn_const.sub continuousOn_id).mul hcont1)).sub
      (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)))
  have hg_eq : g a = g b := by
    have hga : g a = 0 := by dsimp [g]; ring
    have hgb : g b = 0 := by
      dsimp [g, K]
      field_simp [hba_ne]
      ring
    rw [hga, hgb]
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero hab hg_cont hg_eq
  refine ⟨ξ, hξ_mem, ?_⟩
  have hξ_ioo : Set.Ioo a b ∈ nhds ξ := isOpen_Ioo.mem_nhds hξ_mem
  have hf_at : HasDerivAt f (deriv f ξ) ξ :=
    (hdiff1.mono Set.Ioo_subset_Icc_self |>.differentiableAt hξ_ioo).hasDerivAt
  have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ :=
    (hdiff2.differentiableAt hξ_ioo).hasDerivAt
  have hsub_at : HasDerivAt (fun t => a - t) (-1) ξ := by
    exact (hasDerivAt_id ξ).const_sub a
  have hprod_at : HasDerivAt (fun t => (a - t) * deriv f t)
      ((-1) * deriv f ξ + (a - ξ) * deriv (deriv f) ξ) ξ :=
    hsub_at.mul hf'_at
  have hpow_at : HasDerivAt (fun t => K * (a - t) ^ 2)
      (K * (2 * (a - ξ) ^ 1 * (-1))) ξ := by
    simpa using (hsub_at.pow 2).const_mul K
  have hg_at : HasDerivAt g
      ((0 - deriv f ξ) - ((-1) * deriv f ξ + (a - ξ) * deriv (deriv f) ξ) -
        (K * (2 * (a - ξ) ^ 1 * (-1)))) ξ :=
    (((hasDerivAt_const ξ (f a)).sub hf_at).sub hprod_at).sub hpow_at
  have hcalc : deriv g ξ = (a - ξ) * (2 * K - deriv (deriv f) ξ) := by
    rw [hg_at.deriv]
    ring
  rw [hcalc] at hξ_deriv
  have haξ_ne : a - ξ ≠ 0 := (sub_neg.mpr hξ_mem.1).ne
  have hK_eq : 2 * K = deriv (deriv f) ξ := by
    have := mul_eq_zero.mp hξ_deriv
    rcases this with h | h
    · exact absurd h haξ_ne
    · linarith
  dsimp [K] at hK_eq
  field_simp [hba_ne] at hK_eq ⊢
  linarith

-- Zone 4: Discrete Convexity Helper Lemma for Proposition 3

/--
Discrete convexity: if `c : ℕ → ℝ` satisfies `c k ≤ (c (k - 1) + c (k + 1)) / 2`
for all `1 ≤ k < p`, then for all `k ≤ p`,
`c k ≤ (1 - k / p) * c 0 + (k / p) * c p`.
-/
private lemma discrete_convex_bound
    (c : ℕ → ℝ) (p : ℕ) (hp : 1 ≤ p)
    (hconv : ∀ k, 1 ≤ k → k < p → c k ≤ (c (k - 1) + c (k + 1)) / 2) :
    ∀ k, k ≤ p → c k ≤ (1 - (k : ℝ) / p) * c 0 + ((k : ℝ) / p) * c p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let d : ℕ → ℝ := fun k => c k - ((1 - (k : ℝ) / p) * c 0 + ((k : ℝ) / p) * c p)
  have hd0 : d 0 = 0 := by dsimp [d]; simp
  have hdp : d p = 0 := by
    dsimp [d]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp [hp_ne]
    ring
  have hd_conv : ∀ k, 1 ≤ k → k < p → d k ≤ (d (k - 1) + d (k + 1)) / 2 := by
    intro k hk1 hkp
    have hc := hconv k hk1 hkp
    dsimp [d]
    have hcast_prev : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    have hcast_next : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast_prev, hcast_next]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hlin :
        ((1 - ((k : ℝ) - 1) / p) * c 0 + ((k : ℝ) - 1) / p * c p +
          ((1 - ((k : ℝ) + 1) / p) * c 0 + ((k : ℝ) + 1) / p * c p)) / 2 =
        (1 - (k : ℝ) / p) * c 0 + (k : ℝ) / p * c p := by
      field_simp [hp_ne]; ring
    linarith
  -- Suppose for contradiction there exists k ≤ p with d k > 0.
  intro k hk
  by_contra hlt
  push Not at hlt
  have hdk_pos : 0 < d k := by dsimp [d]; linarith
  -- Choose the maximum of d on Finset.range (p + 1), picking the smallest maximizer.
  have hne : (Finset.range (p + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (p + 1)) d hne
  have hm_le : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hdm_pos : 0 < d m := lt_of_lt_of_le hdk_pos (hm_max k (Finset.mem_range.mpr (by omega)))
  -- Show by well-founded descent on m that there is a maximizer with d (m' - 1) < d m'.
  have hex : ∃ m', m' ≤ p ∧ d m' = d m ∧ (∀ j, j < m' → d j < d m') := by
    classical
    let S := (Finset.range (p + 1)).filter (fun j => d j = d m)
    have hS_ne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, rfl⟩⟩
    let m' := S.min' hS_ne
    have hm'_S : m' ∈ S := Finset.min'_mem S hS_ne
    have hm'_mem : m' ∈ Finset.range (p + 1) := (Finset.mem_filter.mp hm'_S).1
    have hm'_eq : d m' = d m := (Finset.mem_filter.mp hm'_S).2
    refine ⟨m', Nat.le_of_lt_succ (Finset.mem_range.mp hm'_mem), hm'_eq, ?_⟩
    intro j hj
    have hj_mem : j ∈ Finset.range (p + 1) :=
      Finset.mem_range.mpr (lt_trans hj (Finset.mem_range.mp hm'_mem))
    have hle : d j ≤ d m' := hm'_eq ▸ hm_max j hj_mem
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨hj_mem, heq.trans hm'_eq⟩
    exact absurd (Finset.min'_le S j hj_S) (not_le.mpr hj)
  obtain ⟨m', hm'_le, hm'_eq, hm'_min⟩ := hex
  have hm'_pos : 1 ≤ m' := by
    by_contra h0
    have hm'0 : m' = 0 := by omega
    rw [hm'0, hd0] at hm'_eq
    linarith
  have hm'_lt : m' < p := by
    by_contra hge
    have hm'p : m' = p := by omega
    rw [hm'p, hdp] at hm'_eq
    linarith
  have hprev_lt : d (m' - 1) < d m' := hm'_min (m' - 1) (by omega)
  have hnext_le : d (m' + 1) ≤ d m' :=
    hm'_eq ▸ hm_max (m' + 1) (Finset.mem_range.mpr (by omega))
  have hc := hd_conv m' hm'_pos hm'_lt
  linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
**Landau-Kolmogorov Inequality (Proposition 1, `I = ℝ`).**
If `f : ℝ → ℝ` is twice differentiable on `ℝ` with `|f x| ≤ M₀` and `|f'' x| ≤ M₂`
for all `x ∈ ℝ`, then `|f' x| ≤ √(2 M₀ M₂)` for all `x ∈ ℝ`.
-/
theorem landau_kolmogorov_prop1
    (f : ℝ → ℝ) (M₀ M₂ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    (hdiff1 : Differentiable ℝ f)
    (hdiff2 : Differentiable ℝ (deriv f))
    (hbound0 : ∀ x, |f x| ≤ M₀)
    (hbound2 : ∀ x, |deriv (deriv f) x| ≤ M₂) :
    ∀ x, |deriv f x| ≤ Real.sqrt (2 * M₀ * M₂) := by
  intro x
  -- Step 1: For every h > 0, |f'(x)| ≤ M₀ / h + (h / 2) * M₂.
  have h_est : ∀ h : ℝ, 0 < h → |deriv f x| ≤ M₀ / h + h / 2 * M₂ := by
    intro h hh
    have hx_lt_xh : x < x + h := by linarith
    have xmh_lt_x : x - h < x := by linarith
    obtain ⟨ξ₁, _, hT1⟩ := taylor_order1_right f x (x + h) hx_lt_xh
      hdiff1.differentiableOn hdiff2.continuous.continuousOn hdiff2.differentiableOn
    obtain ⟨ξ₂, _, hT2⟩ := taylor_order1_left f (x - h) x xmh_lt_x
      hdiff1.differentiableOn hdiff2.continuous.continuousOn hdiff2.differentiableOn
    have hdiff_eq : 2 * h * deriv f x =
        f (x + h) - f (x - h) - h ^ 2 / 2 * (deriv (deriv f) ξ₁ - deriv (deriv f) ξ₂) := by
      have hs1 : x + h - x = h := by ring
      have hs2 : x - (x - h) = h := by ring
      rw [hs1] at hT1
      rw [hs2] at hT2
      linarith
    have htri : |2 * h * deriv f x| ≤ 2 * M₀ + h ^ 2 * M₂ := by
      rw [hdiff_eq]
      calc |f (x + h) - f (x - h) - h ^ 2 / 2 * (deriv (deriv f) ξ₁ - deriv (deriv f) ξ₂)|
          ≤ |f (x + h) - f (x - h)| + |h ^ 2 / 2 * (deriv (deriv f) ξ₁ - deriv (deriv f) ξ₂)| :=
            abs_sub _ _
        _ ≤ (|f (x + h)| + |f (x - h)|) +
            (h ^ 2 / 2 * (|deriv (deriv f) ξ₁| + |deriv (deriv f) ξ₂|)) := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_of_nonneg (by positivity)]
              gcongr
              exact abs_sub _ _
        _ ≤ (M₀ + M₀) + h ^ 2 / 2 * (M₂ + M₂) := by
            gcongr
            · exact hbound0 _
            · exact hbound0 _
            · exact hbound2 _
            · exact hbound2 _
        _ = 2 * M₀ + h ^ 2 * M₂ := by ring
    have habs : |2 * h * deriv f x| = 2 * h * |deriv f x| := by
      rw [abs_mul, abs_of_pos (by linarith)]
    rw [habs] at htri
    have h2h_pos : 0 < 2 * h := by linarith
    calc |deriv f x|
        = (2 * h * |deriv f x|) / (2 * h) := by field_simp [h2h_pos.ne']
      _ ≤ (2 * M₀ + h ^ 2 * M₂) / (2 * h) := by gcongr
      _ = M₀ / h + h / 2 * M₂ := by field_simp [h2h_pos.ne']
  -- Step 2: Handle degenerate cases M₀ = 0 or M₂ = 0, then optimize at h* = √(2 M₀ / M₂).
  rcases hM₀.eq_or_lt with rfl | hM₀_pos
  · -- M₀ = 0 implies f = 0 everywhere, hence deriv f x = 0.
    have hfx : f = fun _ => 0 := by
      ext t
      have := hbound0 t
      exact abs_nonpos_iff.mp this
    rw [hfx, deriv_const, abs_zero]
    positivity
  rcases hM₂.eq_or_lt with rfl | hM₂_pos
  · -- M₂ = 0: take h large enough so M₀ / h < ε.
    rw [mul_zero, Real.sqrt_zero]
    by_contra hpos
    push Not at hpos
    have hbig := h_est (M₀ / |deriv f x| + 1) (by positivity)
    rw [mul_zero, add_zero] at hbig
    have hlt : M₀ / (M₀ / |deriv f x| + 1) < |deriv f x| := by
      have hd_pos : 0 < |deriv f x| := hpos
      have hden_pos : 0 < M₀ / |deriv f x| + 1 := by positivity
      rw [div_lt_iff₀ hden_pos]
      have : |deriv f x| * (M₀ / |deriv f x| + 1) = M₀ + |deriv f x| := by
        field_simp [hd_pos.ne']
      linarith
    linarith
  -- Main case: M₀ > 0 and M₂ > 0.
  set hstar : ℝ := Real.sqrt (2 * M₀ / M₂)
  have hhstar_pos : 0 < hstar := Real.sqrt_pos.mpr (by positivity)
  have hmain := h_est hstar hhstar_pos
  have heval : M₀ / hstar + hstar / 2 * M₂ = Real.sqrt (2 * M₀ * M₂) := by
    have hsq : hstar ^ 2 = 2 * M₀ / M₂ := Real.sq_sqrt (by positivity)
    have hprod_nonneg : 0 ≤ M₀ / hstar + hstar / 2 * M₂ := by positivity
    have hlhs_sq : (M₀ / hstar + hstar / 2 * M₂) ^ 2 = 2 * M₀ * M₂ := by
      have hh_ne : hstar ≠ 0 := hhstar_pos.ne'
      have hM₂_ne : M₂ ≠ 0 := hM₂_pos.ne'
      have : (M₀ / hstar + hstar / 2 * M₂) ^ 2 =
          M₀ ^ 2 / hstar ^ 2 + M₀ * M₂ + hstar ^ 2 * M₂ ^ 2 / 4 := by
        field_simp [hh_ne]; ring
      rw [this, hsq]
      field_simp [hM₀_pos.ne', hM₂_ne]
      ring
    rw [← hlhs_sq, Real.sqrt_sq hprod_nonneg]
  linarith

/--
**Landau-Kolmogorov Inequality (Proposition 2, bounded interval `|I| ≥ 4√(M₀/M₂)`).**
If `f` is twice differentiable on `[a, b]` with `b - a ≥ 4√(M₀/M₂)`, `M₀ ≥ 0`, `M₂ > 0`,
`|f x| ≤ M₀` on `[a, b]`, and `|f'' x| ≤ M₂` on `(a, b)`, then
`|f' x| ≤ 2√(M₀ M₂)` for all `x ∈ [a, b]`.
-/
theorem landau_kolmogorov_prop2
    (f : ℝ → ℝ) (a b M₀ M₂ : ℝ)
    (hab : a < b) (hM₀ : 0 ≤ M₀) (hM₂ : 0 < M₂)
    (hlen : 4 * Real.sqrt (M₀ / M₂) ≤ b - a)
    (hdiff1 : DifferentiableOn ℝ f (Set.Icc a b))
    (hcont1 : ContinuousOn (deriv f) (Set.Icc a b))
    (hdiff2 : DifferentiableOn ℝ (deriv f) (Set.Ioo a b))
    (hbound0 : ∀ x ∈ Set.Icc a b, |f x| ≤ M₀)
    (hbound2 : ∀ x ∈ Set.Ioo a b, |deriv (deriv f) x| ≤ M₂) :
    ∀ x ∈ Set.Icc a b, |deriv f x| ≤ 2 * Real.sqrt (M₀ * M₂) := by
  intro x hx
  rcases hM₀.eq_or_lt with rfl | hM₀_pos
  · -- M₀ = 0 implies f = 0 on [a, b], so deriv f x = 0 on (a, b) and by continuity on [a, b].
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    have hzero_on : ∀ t ∈ Set.Icc a b, f t = 0 := fun t ht => abs_nonpos_iff.mp (hbound0 t ht)
    have hzero_deriv : ∀ t ∈ Set.Ioo a b, deriv f t = 0 := by
      intro t ht
      have hev : f =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact hzero_on u (Set.Ioo_subset_Icc_self hu)
      rw [hev.deriv_eq, deriv_const]
    have hclos : x ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]; exact hx
    have : deriv f x = 0 := by
      by_contra hne
      have hpos : 0 < |deriv f x| := abs_pos.mpr hne
      have hct : ContinuousWithinAt (deriv f) (Set.Icc a b) x := hcont1 x hx
      rw [Metric.continuousWithinAt_iff] at hct
      obtain ⟨δ, hδ_pos, hδ⟩ := hct |deriv f x| hpos
      have hball : ∃ t ∈ Set.Ioo a b, dist x t < δ :=
        Metric.mem_closure_iff.mp hclos δ hδ_pos
      obtain ⟨t, ht_ioo, ht_dist⟩ := hball
      have := hδ (Set.Ioo_subset_Icc_self ht_ioo) (by rwa [dist_comm])
      rw [hzero_deriv t ht_ioo, Real.dist_eq, zero_sub, abs_neg] at this
      exact lt_irrefl _ this
    rw [this, abs_zero]
  -- Main case: M₀ > 0 and M₂ > 0.
  set h : ℝ := 2 * Real.sqrt (M₀ / M₂)
  have hh_pos : 0 < h := by positivity
  have hba_ge : 2 * h ≤ b - a := by dsimp [h]; linarith
  have heval : 2 * M₀ / h + h / 2 * M₂ = 2 * Real.sqrt (M₀ * M₂) := by
    have hsq : (Real.sqrt (M₀ / M₂)) ^ 2 = M₀ / M₂ := Real.sq_sqrt (by positivity)
    have hsq_h : h ^ 2 = 4 * M₀ / M₂ := by dsimp [h]; rw [mul_pow, hsq]; ring
    have hnonneg : 0 ≤ 2 * M₀ / h + h / 2 * M₂ := by positivity
    have hlhs_sq : (2 * M₀ / h + h / 2 * M₂) ^ 2 = (2 * Real.sqrt (M₀ * M₂)) ^ 2 := by
      have hh_ne : h ≠ 0 := hh_pos.ne'
      have hM₂_ne : M₂ ≠ 0 := hM₂.ne'
      have h1 : (2 * M₀ / h + h / 2 * M₂) ^ 2 =
          4 * M₀ ^ 2 / h ^ 2 + 2 * M₀ * M₂ + h ^ 2 * M₂ ^ 2 / 4 := by
        field_simp [hh_ne]; ring
      rw [h1, hsq_h, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hM₀_pos.ne', hM₂_ne]
      ring
    nlinarith [Real.sqrt_nonneg (M₀ * M₂)]
  -- Either [x, x + h] ⊆ [a, b] or [x - h, x] ⊆ [a, b].
  by_cases hright : x + h ≤ b
  · have hsub_icc : Set.Icc x (x + h) ⊆ Set.Icc a b :=
      fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hright⟩
    have hsub_ioo : Set.Ioo x (x + h) ⊆ Set.Ioo a b :=
      fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hright⟩
    obtain ⟨ξ, hξ_mem, hT⟩ := taylor_order1_right f x (x + h) (by linarith)
      (hdiff1.mono hsub_icc) (hcont1.mono hsub_icc) (hdiff2.mono hsub_ioo)
    have hEq : h * deriv f x = f (x + h) - f x - h ^ 2 / 2 * deriv (deriv f) ξ := by
      have hs : x + h - x = h := by ring
      rw [hs] at hT; linarith
    have htri : h * |deriv f x| ≤ 2 * M₀ + h ^ 2 / 2 * M₂ := by
      have habs : h * |deriv f x| = |h * deriv f x| := by
        rw [abs_mul, abs_of_pos hh_pos]
      rw [habs, hEq]
      calc |f (x + h) - f x - h ^ 2 / 2 * deriv (deriv f) ξ|
          ≤ |f (x + h) - f x| + |h ^ 2 / 2 * deriv (deriv f) ξ| := abs_sub _ _
        _ ≤ (|f (x + h)| + |f x|) + h ^ 2 / 2 * |deriv (deriv f) ξ| := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (M₀ + M₀) + h ^ 2 / 2 * M₂ := by
            gcongr
            · exact hbound0 (x + h) ⟨by linarith [hx.1], hright⟩
            · exact hbound0 x hx
            · exact hbound2 ξ (hsub_ioo hξ_mem)
        _ = 2 * M₀ + h ^ 2 / 2 * M₂ := by ring
    calc |deriv f x|
        = (h * |deriv f x|) / h := by field_simp [hh_pos.ne']
      _ ≤ (2 * M₀ + h ^ 2 / 2 * M₂) / h := by gcongr
      _ = 2 * M₀ / h + h / 2 * M₂ := by field_simp [hh_pos.ne']
      _ = 2 * Real.sqrt (M₀ * M₂) := heval
  · push Not at hright
    have hleft : a ≤ x - h := by linarith [hx.1, hx.2, hba_ge]
    have hsub_icc : Set.Icc (x - h) x ⊆ Set.Icc a b :=
      fun t ht => ⟨le_trans hleft ht.1, le_trans ht.2 hx.2⟩
    have hsub_ioo : Set.Ioo (x - h) x ⊆ Set.Ioo a b :=
      fun t ht => ⟨lt_of_le_of_lt hleft ht.1, lt_of_lt_of_le ht.2 hx.2⟩
    obtain ⟨ξ, hξ_mem, hT⟩ := taylor_order1_left f (x - h) x (by linarith)
      (hdiff1.mono hsub_icc) (hcont1.mono hsub_icc) (hdiff2.mono hsub_ioo)
    have hEq : h * deriv f x = f x - f (x - h) + h ^ 2 / 2 * deriv (deriv f) ξ := by
      have hs : x - (x - h) = h := by ring
      rw [hs] at hT; linarith
    have htri : h * |deriv f x| ≤ 2 * M₀ + h ^ 2 / 2 * M₂ := by
      have habs : h * |deriv f x| = |h * deriv f x| := by
        rw [abs_mul, abs_of_pos hh_pos]
      rw [habs, hEq]
      calc |f x - f (x - h) + h ^ 2 / 2 * deriv (deriv f) ξ|
          ≤ |f x - f (x - h)| + |h ^ 2 / 2 * deriv (deriv f) ξ| := abs_add_le _ _
        _ ≤ (|f x| + |f (x - h)|) + h ^ 2 / 2 * |deriv (deriv f) ξ| := by
            gcongr
            · exact abs_sub _ _
            · rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (M₀ + M₀) + h ^ 2 / 2 * M₂ := by
            gcongr
            · exact hbound0 x hx
            · exact hbound0 (x - h) ⟨hleft, by linarith [hx.2]⟩
            · exact hbound2 ξ (hsub_ioo hξ_mem)
        _ = 2 * M₀ + h ^ 2 / 2 * M₂ := by ring
    calc |deriv f x|
        = (h * |deriv f x|) / h := by field_simp [hh_pos.ne']
      _ ≤ (2 * M₀ + h ^ 2 / 2 * M₂) / h := by gcongr
      _ = 2 * M₀ / h + h / 2 * M₂ := by field_simp [hh_pos.ne']
      _ = 2 * Real.sqrt (M₀ * M₂) := heval

/--
**Landau-Kolmogorov Inequality (Proposition 3, higher derivatives on `ℝ`).**
For `f : ℝ → ℝ` with `iteratedDeriv k f` differentiable for `k < p` and uniformly bounded
by `M k = ⨆ x, |iteratedDeriv k f x|` for all `k ≤ p` (with `M k > 0`), we have
`M k ≤ 2 ^ (k * (p - k) / 2) * M 0 ^ (1 - k / p) * M p ^ (k / p)` for all `k ≤ p`.
-/
theorem landau_kolmogorov_prop3
    (f : ℝ → ℝ) (p : ℕ) (hp : 1 ≤ p)
    (hdiff : ∀ k < p, Differentiable ℝ (iteratedDeriv k f))
    (hbdd : ∀ k ≤ p, BddAbove (Set.range fun x : ℝ => |iteratedDeriv k f x|))
    (hpos : ∀ k ≤ p, 0 < ⨆ x : ℝ, |iteratedDeriv k f x|) :
    ∀ k ≤ p,
      (⨆ x : ℝ, |iteratedDeriv k f x|) ≤
        (2 : ℝ) ^ (((k : ℝ) * ((p : ℝ) - k)) / 2) *
          (⨆ x : ℝ, |iteratedDeriv 0 f x|) ^ (1 - (k : ℝ) / p) *
          (⨆ x : ℝ, |iteratedDeriv p f x|) ^ ((k : ℝ) / p) := by
  let M : ℕ → ℝ := fun k => ⨆ x : ℝ, |iteratedDeriv k f x|
  let c : ℕ → ℝ := fun k => Real.log (M k) / Real.log 2 + (k : ℝ) ^ 2 / 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstep : ∀ k, 1 ≤ k → k < p → M k ≤ Real.sqrt (2 * M (k - 1) * M (k + 1)) := by
    intro k hk1 hkp
    have hdiff1 : Differentiable ℝ (iteratedDeriv (k - 1) f) := hdiff (k - 1) (by omega)
    have heq_d1 : deriv (iteratedDeriv (k - 1) f) = iteratedDeriv k f := by
      have := (iteratedDeriv_succ (f := f) (n := k - 1)).symm
      simpa [Nat.sub_add_cancel hk1] using this
    have heq_d2 : deriv (deriv (iteratedDeriv (k - 1) f)) = iteratedDeriv (k + 1) f := by
      rw [heq_d1]
      exact (iteratedDeriv_succ (f := f) (n := k)).symm
    have hdiff2 : Differentiable ℝ (deriv (iteratedDeriv (k - 1) f)) := by
      rw [heq_d1]; exact hdiff k hkp
    have hbd0 : ∀ x, |iteratedDeriv (k - 1) f x| ≤ M (k - 1) :=
      fun x => le_ciSup (hbdd (k - 1) (by omega)) x
    have hbd2 : ∀ x, |deriv (deriv (iteratedDeriv (k - 1) f)) x| ≤ M (k + 1) := by
      rw [heq_d2]
      exact fun x => le_ciSup (hbdd (k + 1) (by omega)) x
    have hpt := landau_kolmogorov_prop1 (iteratedDeriv (k - 1) f) (M (k - 1)) (M (k + 1))
      (hpos (k - 1) (by omega)).le (hpos (k + 1) (by omega)).le hdiff1 hdiff2 hbd0 hbd2
    rw [heq_d1] at hpt
    exact ciSup_le hpt
  have hconv : ∀ k, 1 ≤ k → k < p → c k ≤ (c (k - 1) + c (k + 1)) / 2 := by
    intro k hk1 hkp
    have hM := hstep k hk1 hkp
    have hMk_pos : 0 < M k := hpos k (by omega)
    have hMm_pos : 0 < M (k - 1) := hpos (k - 1) (by omega)
    have hMp_pos : 0 < M (k + 1) := hpos (k + 1) (by omega)
    have hlog := Real.log_le_log hMk_pos hM
    rw [Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hMp_pos.ne',
        Real.log_mul (by norm_num) hMm_pos.ne'] at hlog
    have hdiv : Real.log (M k) / Real.log 2 ≤
        (Real.log (M (k - 1)) / Real.log 2 + Real.log (M (k + 1)) / Real.log 2) / 2 + 1 / 2 := by
      have : Real.log (M k) / Real.log 2 ≤
          ((Real.log 2 + Real.log (M (k - 1)) + Real.log (M (k + 1))) / 2) / Real.log 2 := by
        exact div_le_div_of_nonneg_right hlog hlog2_pos.le
      calc Real.log (M k) / Real.log 2
          ≤ ((Real.log 2 + Real.log (M (k - 1)) + Real.log (M (k + 1))) / 2) / Real.log 2 := this
        _ = (Real.log (M (k - 1)) / Real.log 2 + Real.log (M (k + 1)) / Real.log 2) / 2 + 1 / 2 := by
            field_simp [hlog2_pos.ne']; ring
    dsimp [c]
    have hcast_prev : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    have hcast_next : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast_prev, hcast_next]
    linarith
  intro k hk
  have hdisc := discrete_convex_bound c p hp hconv k hk
  dsimp [c] at hdisc
  have hlog_bound : Real.log (M k) ≤
      (((k : ℝ) * ((p : ℝ) - k)) / 2) * Real.log 2 +
        (1 - (k : ℝ) / p) * Real.log (M 0) +
        ((k : ℝ) / p) * Real.log (M p) := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : Real.log (M k) / Real.log 2 ≤
        ((k : ℝ) * ((p : ℝ) - k)) / 2 +
          (1 - (k : ℝ) / p) * (Real.log (M 0) / Real.log 2) +
          ((k : ℝ) / p) * (Real.log (M p) / Real.log 2) := by
      have : (k : ℝ) / p * ((p : ℝ) ^ 2 / 2) - (k : ℝ) ^ 2 / 2 =
          (k : ℝ) * ((p : ℝ) - k) / 2 := by
        field_simp [hp_ne]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsub hlog2_pos.le
    calc Real.log (M k)
        = Real.log (M k) / Real.log 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (((k : ℝ) * ((p : ℝ) - k)) / 2 +
            (1 - (k : ℝ) / p) * (Real.log (M 0) / Real.log 2) +
            ((k : ℝ) / p) * (Real.log (M p) / Real.log 2)) * Real.log 2 := hmul
      _ = (((k : ℝ) * ((p : ℝ) - k)) / 2) * Real.log 2 +
            (1 - (k : ℝ) / p) * Real.log (M 0) +
            ((k : ℝ) / p) * Real.log (M p) := by field_simp [hlog2_pos.ne']
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (hpos k hk), Real.exp_add, Real.exp_add] at hexp
  have hr1 : Real.exp ((((k : ℝ) * ((p : ℝ) - k)) / 2) * Real.log 2) =
      (2 : ℝ) ^ (((k : ℝ) * ((p : ℝ) - k)) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hr2 : Real.exp ((1 - (k : ℝ) / p) * Real.log (M 0)) =
      (M 0) ^ (1 - (k : ℝ) / p) := by
    rw [Real.rpow_def_of_pos (hpos 0 (Nat.zero_le p)), mul_comm]
  have hr3 : Real.exp (((k : ℝ) / p) * Real.log (M p)) =
      (M p) ^ ((k : ℝ) / p) := by
    rw [Real.rpow_def_of_pos (hpos p le_rfl), mul_comm]
  rw [hr1, hr2, hr3] at hexp
  exact hexp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `landau_kolmogorov_prop1` are jointly satisfiable
with the non-constant function `f x = Real.sin x` (`M₀ = 1`, `M₂ = 1`).
-/
lemma landau_kolmogorov_prop1_witness :
    ∃ (f : ℝ → ℝ) (M₀ M₂ : ℝ),
      0 < M₀ ∧ 0 < M₂ ∧
      Differentiable ℝ f ∧
      Differentiable ℝ (deriv f) ∧
      (∀ x, |f x| ≤ M₀) ∧
      (∀ x, |deriv (deriv f) x| ≤ M₂) := by
  refine ⟨Real.sin, 1, 1, by norm_num, by norm_num, Real.differentiable_sin, ?_,
    Real.abs_sin_le_one, ?_⟩
  · simp [Real.deriv_sin]
  · intro x
    rw [Real.deriv_sin, Real.deriv_cos, abs_neg]
    exact Real.abs_sin_le_one x

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.landau_kolmogorov_prop1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landau_kolmogorov_prop1

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.landau_kolmogorov_prop2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landau_kolmogorov_prop2

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.landau_kolmogorov_prop3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landau_kolmogorov_prop3

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.landau_kolmogorov_prop1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landau_kolmogorov_prop1_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
