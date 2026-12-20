-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 2 - Rules of Differentiation
# Target: Theorem: Higher-Order Smoothness of the Carathéodory Factor
# Markdown Proof: [[Proof of Higher-Order Smoothness of the Carathéodory Factor]]
# Primary Source: Constantin Carathéodory, *Theory of Functions of a Complex Variable*, 1954;
  see also Terence Tao, *Analysis I*, 4th ed., 2022.
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The open domain `U ⊆ ℝ` is represented as `U : Set ℝ` with `IsOpen U` and `x₀ ∈ U`.
  The regularity hypothesis `φ ∈ C^{n-1}(U)` with `n ≥ 1` is encoded as
  `ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) φ U` and `1 ≤ n`.
  The conclusion gives the exact identity
  `iteratedDeriv n f x₀ = (n : ℝ) * iteratedDeriv (n - 1) φ x₀`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses canonical Mathlib types `ContDiffOn`, `iteratedDeriv`, and `IsOpen`.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a Carathéodory factorization on an open set `U` containing `x₀` with a factor `φ`
continuous at `x₀` yields `HasDerivAt f (φ x₀) x₀`.
-/
private lemma hasDerivAt_of_caratheodory
    (U : Set ℝ)
    (f φ : ℝ → ℝ)
    (x₀ : ℝ)
    (h_open : IsOpen U)
    (h_mem : x₀ ∈ U)
    (h_cont : ContinuousAt φ x₀)
    (h_fact : ∀ x ∈ U, f x - f x₀ = φ x * (x - x₀)) :
    HasDerivAt f (φ x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h_ev : ∀ᶠ x in 𝓝[≠] x₀, x ∈ U ∧ x ≠ x₀ := by
    have hU : ∀ᶠ x in 𝓝[≠] x₀, x ∈ U := nhdsWithin_le_nhds (h_open.mem_nhds h_mem)
    exact Filter.Eventually.and hU self_mem_nhdsWithin
  have h_tendsto : Tendsto φ (𝓝[≠] x₀) (𝓝 (φ x₀)) :=
    h_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine h_tendsto.congr' ?_
  filter_upwards [h_ev] with x ⟨hxU, hxne⟩
  have h_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxne
  rw [slope_def_field, h_fact x hxU]
  field_simp [h_ne]

/--
If `φ ∈ C^{k+1}(U)` on an open set `U`, then `iteratedDeriv k φ` is differentiable at every `x ∈ U`.
-/
private lemma differentiableAt_iteratedDeriv_of_contDiffOn
    (U : Set ℝ)
    (h_open : IsOpen U) :
    ∀ (k : ℕ) (φ : ℝ → ℝ) (x : ℝ),
      x ∈ U →
      ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) φ U →
      DifferentiableAt ℝ (iteratedDeriv k φ) x := by
  intro k
  induction k with
  | zero =>
    intro φ x hx h_cd
    rw [iteratedDeriv_zero]
    exact (h_cd.contDiffAt (h_open.mem_nhds hx)).differentiableAt (by simp)
  | succ k ih =>
    intro φ x hx h_cd
    rw [iteratedDeriv_succ']
    exact ih (deriv φ) x hx (h_cd.deriv_of_isOpen h_open (by simp))

/--
Inductive core: for every `k : ℕ`, if `φ ∈ C^k(U)` on an open set `U` containing `x₀` and
`f x - f x₀ = φ x * (x - x₀)` on `U`, then `iteratedDeriv k f` is differentiable at `x₀`
and `iteratedDeriv (k + 1) f x₀ = (k + 1 : ℝ) * iteratedDeriv k φ x₀`.
-/
private lemma iteratedDeriv_caratheodory_aux
    (U : Set ℝ)
    (x₀ : ℝ)
    (h_open : IsOpen U)
    (h_mem : x₀ ∈ U) :
    ∀ (k : ℕ) (f φ : ℝ → ℝ),
      ContDiffOn ℝ (k : ℕ) φ U →
      (∀ x ∈ U, f x - f x₀ = φ x * (x - x₀)) →
      DifferentiableAt ℝ (iteratedDeriv k f) x₀ ∧
        iteratedDeriv (k + 1) f x₀ = ((k + 1 : ℕ) : ℝ) * iteratedDeriv k φ x₀ := by
  intro k
  induction k with
  | zero =>
    intro f φ h_cd h_fact
    have h_cont : ContinuousAt φ x₀ :=
      (h_cd.continuousOn.continuousWithinAt h_mem).continuousAt (h_open.mem_nhds h_mem)
    have h_deriv : HasDerivAt f (φ x₀) x₀ :=
      hasDerivAt_of_caratheodory U f φ x₀ h_open h_mem h_cont h_fact
    constructor
    · simpa [iteratedDeriv_zero] using h_deriv.differentiableAt
    · simp [iteratedDeriv_one, iteratedDeriv_zero, h_deriv.deriv]
  | succ k ih =>
    intro f φ h_cd h_fact
    let g : ℝ → ℝ := fun x => deriv φ x * (x - x₀)
    have h_dφ_cd : ContDiffOn ℝ (k : ℕ) (deriv φ) U := by
      have h1 : ContDiffOn ℝ ((k : ℕ) : WithTop ℕ∞) (deriv φ) U :=
        (h_cd.deriv_of_isOpen h_open (by simp))
      exact h1
    have h_g_fact : ∀ x ∈ U, g x - g x₀ = deriv φ x * (x - x₀) := by
      intro x _
      simp [g]
    obtain ⟨h_g_diff, h_g_val⟩ := ih g (deriv φ) h_dφ_cd h_g_fact
    have h_φ_diff_at : DifferentiableAt ℝ (iteratedDeriv k φ) x₀ :=
      differentiableAt_iteratedDeriv_of_contDiffOn U h_open k φ x₀ h_mem h_cd
    have h_deriv_f_eq : ∀ x ∈ U, deriv f x = g x + φ x := by
      intro x hx
      have h_f_eq : f =ᶠ[𝓝 x] fun y => φ y * (y - x₀) + f x₀ := by
        filter_upwards [h_open.mem_nhds hx] with y hy
        linarith [h_fact y hy]
      have h_φ_d : DifferentiableAt ℝ φ x :=
        (h_cd.contDiffAt (h_open.mem_nhds hx)).differentiableAt (by simp)
      have h_rhs : HasDerivAt (fun y => φ y * (y - x₀) + f x₀) (deriv φ x * (x - x₀) + φ x * 1) x :=
        (h_φ_d.hasDerivAt.mul ((hasDerivAt_id x).sub_const x₀)).add_const (f x₀)
      have h_f_d : HasDerivAt f (g x + φ x) x := by
        simpa [g] using h_rhs.congr_of_eventuallyEq h_f_eq
      exact h_f_d.deriv
    have h_iter_eq : iteratedDeriv (k + 1) f =ᶠ[𝓝 x₀]
        fun x => iteratedDeriv k g x + iteratedDeriv k φ x := by
      filter_upwards [h_open.mem_nhds h_mem] with x hx
      have h_df_eq : deriv f =ᶠ[𝓝 x] fun y => g y + φ y := by
        filter_upwards [h_open.mem_nhds hx] with y hy
        exact h_deriv_f_eq y hy
      have h_g_cdAt : ContDiffAt ℝ (k : ℕ) g x := by
        exact (h_dφ_cd.contDiffAt (h_open.mem_nhds hx)).mul (contDiffAt_id.sub contDiffAt_const)
      have h_φ_cdAt : ContDiffAt ℝ (k : ℕ) φ x := by
        exact (h_cd.contDiffAt (h_open.mem_nhds hx)).of_le (by norm_cast; omega)
      rw [iteratedDeriv_succ', h_df_eq.iteratedDeriv_eq]
      exact iteratedDeriv_add h_g_cdAt h_φ_cdAt
    have h_sum_diff : DifferentiableAt ℝ (fun x => iteratedDeriv k g x + iteratedDeriv k φ x) x₀ :=
      h_g_diff.add h_φ_diff_at
    constructor
    · exact (h_iter_eq.differentiableAt_iff).mpr h_sum_diff
    · rw [iteratedDeriv_succ, h_iter_eq.deriv_eq]
      have h_d_add : deriv (fun x => iteratedDeriv k g x + iteratedDeriv k φ x) x₀ =
          deriv (iteratedDeriv k g) x₀ + deriv (iteratedDeriv k φ) x₀ :=
        deriv_add h_g_diff h_φ_diff_at
      rw [h_d_add, ← iteratedDeriv_succ, ← iteratedDeriv_succ, h_g_val]
      rw [iteratedDeriv_succ']
      push_cast
      ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Higher-Order Smoothness of the Carathéodory Factor.**
Let `U ⊆ ℝ` be open, `x₀ ∈ U`, and `n ≥ 1`. If `f, φ : ℝ → ℝ` satisfy
`f x - f x₀ = φ x * (x - x₀)` for all `x ∈ U` and `φ ∈ C^{n-1}(U)`, then
`iteratedDeriv n f x₀ = n * iteratedDeriv (n - 1) φ x₀`.
-/
theorem higher_order_caratheodory_smoothness
    (U : Set ℝ)
    (f φ : ℝ → ℝ)
    (x₀ : ℝ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (h_open : IsOpen U)
    (h_mem : x₀ ∈ U)
    (h_cd : ContDiffOn ℝ (n - 1 : ℕ) φ U)
    (h_fact : ∀ x ∈ U, f x - f x₀ = φ x * (x - x₀)) :
    iteratedDeriv n f x₀ = (n : ℝ) * iteratedDeriv (n - 1) φ x₀ := by
  have h := (iteratedDeriv_caratheodory_aux U x₀ h_open h_mem (n - 1) f φ h_cd h_fact).2
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  simpa [hn_eq] using h

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `higher_order_caratheodory_smoothness` are jointly satisfiable
by the non-constant cubic function `f(x) = x^3` on `U = Set.univ` at `x₀ = 1` with `n = 2`
and Carathéodory factor `φ(x) = x^2 + x + 1`.
-/
lemma higher_order_caratheodory_smoothness_witness :
    ∃ (U : Set ℝ) (f φ : ℝ → ℝ) (x₀ : ℝ) (n : ℕ),
      1 ≤ n ∧
      IsOpen U ∧
      x₀ ∈ U ∧
      ContDiffOn ℝ (n - 1 : ℕ) φ U ∧
      (∀ x ∈ U, f x - f x₀ = φ x * (x - x₀)) ∧
      (∃ x₁ ∈ U, ∃ x₂ ∈ U, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, fun x => x ^ 3, fun x => x ^ 2 + x + 1, 1, 2, by decide,
    isOpen_univ, Set.mem_univ 1, ?_, ?_, ?_⟩
  · exact ((contDiff_id.pow 2).add contDiff_id |>.add contDiff_const).contDiffOn
  · intro x _
    ring
  · refine ⟨0, Set.mem_univ 0, 2, Set.mem_univ 2, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.higher_order_caratheodory_smoothness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_caratheodory_smoothness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.higher_order_caratheodory_smoothness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_caratheodory_smoothness_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
