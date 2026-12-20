-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 1 - Differentiable Functions
# Target: Theorem: The Carathéodory Differentiability Criterion
# Markdown Proof: [[Proof of the Caratheodory Differentiability Criterion]]
# Primary Source: Constantin Carathéodory, *Theory of Functions of a Complex Variable*, 1954;
  see also Stephen Abbott, *Understanding Analysis*, 2nd ed., 2015, Exercise 5.2.9
  (ISBN 978-1-4939-2711-1).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function `f : E → ℝ` and auxiliary function `ψ : E → ℝ` are represented as total functions
  `ℝ → ℝ` restricted to the domain set `E : Set ℝ`, using `DifferentiableWithinAt`,
  `ContinuousWithinAt`, and `derivWithin`. The accumulation-point condition `x₀ ∈ E'` is
  expressed as `AccPt x₀ (𝓟 E)`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses canonical Mathlib types `DifferentiableWithinAt`, `ContinuousWithinAt`,
-- `derivWithin`, and `AccPt`.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a Carathéodory factorization with a function `ψ` continuous within `E` at `x₀`
implies `HasDerivWithinAt f (ψ x₀) E x₀`.
-/
private lemma hasDerivWithinAt_of_caratheodory
    (E : Set ℝ)
    (f ψ : ℝ → ℝ)
    (x₀ : ℝ)
    (h_cont : ContinuousWithinAt ψ E x₀)
    (h_fact : ∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) :
    HasDerivWithinAt f (ψ x₀) E x₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h_slope_eq : Set.EqOn (slope f x₀) ψ (E \ {x₀}) := by
    intro x hx
    have h_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx.2
    rw [slope_def_field, h_fact x hx.1]
    field_simp [h_ne]
  have h_tendsto_sdiff : Tendsto ψ (𝓝[E \ {x₀}] x₀) (𝓝 (ψ x₀)) :=
    h_cont.tendsto.mono_left (nhdsWithin_mono x₀ Set.sdiff_subset)
  exact h_tendsto_sdiff.congr' (eventually_nhdsWithin_of_forall fun x hx => (h_slope_eq hx).symm)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**The Carathéodory Differentiability Criterion.**
Let `E ⊆ ℝ`, `f : ℝ → ℝ`, and `x₀ ∈ E ∩ E'`. Then `f` is differentiable within `E` at `x₀`
if and only if there exists `ψ : ℝ → ℝ` continuous within `E` at `x₀` such that
`f x - f x₀ = ψ x * (x - x₀)` for all `x ∈ E`. Moreover, for any such `ψ`,
`ψ x₀ = derivWithin f E x₀`.
-/
theorem caratheodory_differentiability_criterion
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E)) :
    (DifferentiableWithinAt ℝ f E x₀ ↔
      ∃ ψ : ℝ → ℝ,
        ContinuousWithinAt ψ E x₀ ∧
        (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀))) ∧
    (∀ ψ : ℝ → ℝ,
      ContinuousWithinAt ψ E x₀ →
      (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) →
      ψ x₀ = derivWithin f E x₀) := by
  have _ : x₀ ∈ E := h_mem
  have h_neBot : (𝓝[E \ {x₀}] x₀).NeBot := by
    rw [accPt_iff_clusterPt] at h_acc
    have h_eq_filt : 𝓝[E \ {x₀}] x₀ = 𝓝 x₀ ⊓ (𝓟 {x₀}ᶜ ⊓ 𝓟 E) := by
      simp [nhdsWithin, Set.sdiff_eq, inf_comm]
    rw [h_eq_filt]
    exact h_acc.neBot
  constructor
  · constructor
    · -- Necessity (→): construct the continuous local secant slope ψ.
      intro h_diff
      classical
      let ψ : ℝ → ℝ := fun x => if x = x₀ then derivWithin f E x₀ else (f x - f x₀) / (x - x₀)
      refine ⟨ψ, ?_, ?_⟩
      · -- Continuity of ψ within E at x₀.
        have h_psi_x0 : ψ x₀ = derivWithin f E x₀ := by simp [ψ]
        rw [ContinuousWithinAt, h_psi_x0]
        have h_deriv : HasDerivWithinAt f (derivWithin f E x₀) E x₀ := h_diff.hasDerivWithinAt
        have h_slope : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 (derivWithin f E x₀)) :=
          hasDerivWithinAt_iff_tendsto_slope.mp h_deriv
        have h_eq : Set.EqOn (slope f x₀) ψ (E \ {x₀}) := by
          intro x hx
          have h_ne : x ≠ x₀ := hx.2
          simp [ψ, h_ne, slope_def_field]
        have h_sdiff : Tendsto ψ (𝓝[E \ {x₀}] x₀) (𝓝 (derivWithin f E x₀)) :=
          h_slope.congr' (eventually_nhdsWithin_of_forall h_eq)
        have h_pure : Tendsto ψ (pure x₀) (𝓝 (derivWithin f E x₀)) := by
          rw [tendsto_pure_left]
          intro s hs
          rw [← h_psi_x0] at hs
          exact mem_of_mem_nhds hs
        have h_split : 𝓝[E] x₀ = pure x₀ ⊔ 𝓝[E \ {x₀}] x₀ := by
          calc
            𝓝[E] x₀ = 𝓝[insert x₀ (E \ {x₀})] x₀ := by
              rw [Set.insert_sdiff_self_of_mem h_mem]
            _ = 𝓝[{x₀} ∪ (E \ {x₀})] x₀ := by
              rw [Set.insert_eq]
            _ = pure x₀ ⊔ 𝓝[E \ {x₀}] x₀ := by
              rw [nhdsWithin_union, nhdsWithin_singleton]
        rw [h_split]
        exact tendsto_sup.mpr ⟨h_pure, h_sdiff⟩
      · -- Algebraic factorization f x - f x₀ = ψ x * (x - x₀) for all x ∈ E.
        intro x _hx
        by_cases h_eq : x = x₀
        · subst h_eq
          simp [ψ]
        · have h_ne : x - x₀ ≠ 0 := sub_ne_zero.mpr h_eq
          simp [ψ, h_eq]
          field_simp [h_ne]
    · -- Sufficiency (←): recover differentiability from the factorization.
      rintro ⟨ψ, h_cont, h_fact⟩
      exact (hasDerivWithinAt_of_caratheodory E f ψ x₀ h_cont h_fact).differentiableWithinAt
  · -- Identification of the anchor value: ψ x₀ = derivWithin f E x₀.
    intro ψ h_cont h_fact
    have h_hasDeriv : HasDerivWithinAt f (ψ x₀) E x₀ :=
      hasDerivWithinAt_of_caratheodory E f ψ x₀ h_cont h_fact
    have h_diff : DifferentiableWithinAt ℝ f E x₀ := h_hasDeriv.differentiableWithinAt
    have h_t1 : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 (ψ x₀)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp h_hasDeriv
    have h_t2 : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 (derivWithin f E x₀)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp h_diff.hasDerivWithinAt
    exact tendsto_nhds_unique h_t1 h_t2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `caratheodory_differentiability_criterion` are jointly satisfiable
by the non-constant quadratic function `f(x) = x^2` on `E = Set.univ` at `x₀ = 1`, where
`ψ(x) = x + 1` is non-constant and continuous at `1`.
-/
lemma caratheodory_differentiability_criterion_witness :
    ∃ (E : Set ℝ) (f ψ : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      ContinuousWithinAt ψ E x₀ ∧
      (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, fun x => x ^ 2, fun x => x + 1, 1, Set.mem_univ 1, ?_, ?_, ?_, ?_⟩
  · rw [accPt_iff_frequently, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    refine ⟨1 + ε / 2, ?_, ?_, Set.mem_univ _⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      have : 1 + ε / 2 - 1 = ε / 2 := by ring
      rw [this, abs_of_pos (half_pos hε)]
      linarith
    · linarith
  · exact (continuous_id.add continuous_const).continuousWithinAt
  · intro x _
    ring
  · refine ⟨0, Set.mem_univ 0, 2, Set.mem_univ 2, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.caratheodory_differentiability_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caratheodory_differentiability_criterion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.caratheodory_differentiability_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caratheodory_differentiability_criterion_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
