import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 2
# Target: Theorem: Global Properties of Continuous Mappings on Compact Sets
# Markdown Proof: [[Proof of the Global Properties of Continuous Mappings on Compact Sets]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Thms 4.15, 4.16, 4.19
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open Metric Set

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Algebraic Helper Lemmas (None required)

-- Zone 5: Primary Target Theorems

/--
Part 1 (Heine-Cantor Theorem): Every continuous mapping $f : K \to \mathbb{R}^n$
defined on a compact subset $K \subseteq \mathbb{R}^m$ is uniformly continuous on $K$.
-/
theorem uniform_continuous_on_compact
    {m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    UniformContinuousOn f K := by
  exact hK.uniformContinuousOn_of_continuous hf

/--
Part 2 (Boundedness): Every continuous mapping $f : K \to \mathbb{R}^n$
defined on a compact subset $K \subseteq \mathbb{R}^m$ has a bounded image $f(K)$.
-/
theorem bounded_image_on_compact
    {m n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    Bornology.IsBounded (f '' K) := by
  exact (hK.image_of_continuousOn hf).isBounded

/--
Part 3 (Extreme Value Theorem): Every continuous real-valued function $f : K \to \mathbb{R}$
defined on a non-empty compact subset $K \subseteq \mathbb{R}^m$ attains both its global
maximum and its global minimum on $K$.
-/
theorem extreme_value_on_compact
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hKne : K.Nonempty)
    (hK : IsCompact K)
    (hf : ContinuousOn f K) :
    (∃ x_max ∈ K, ∀ x ∈ K, f x ≤ f x_max) ∧
    (∃ x_min ∈ K, ∀ x ∈ K, f x_min ≤ f x) := by
  exact ⟨hK.exists_isMaxOn hKne hf, hK.exists_isMinOn hKne hf⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `uniform_continuous_on_compact`,
`bounded_image_on_compact`, and `extreme_value_on_compact` are jointly satisfied
by a non-empty, non-trivial compact subset of $\mathbb{R}^1$ and a non-constant
continuous mapping.
-/
lemma global_compact_continuity_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      K.Nonempty ∧ K.Nontrivial ∧ IsCompact K ∧
      UniformContinuousOn f K ∧
      Bornology.IsBounded (f '' K) ∧
      (∃ x_max ∈ K, ∀ x ∈ K, g x ≤ g x_max) ∧
      (∃ x_min ∈ K, ∀ x ∈ K, g x_min ≤ g x) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x₀, x₁}
  have hKne : K.Nonempty := ⟨x₀, by simp [K]⟩
  have hKnt : K.Nontrivial := ⟨x₀, by simp [K], x₁, by simp [K], h_ne⟩
  have hK : IsCompact K := (Set.finite_singleton x₁ |>.insert x₀).isCompact
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
  have hf : ContinuousOn f K := continuous_id.continuousOn
  have hg : ContinuousOn g K := (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
  have h_uc := uniform_continuous_on_compact K f hK hf
  have h_bdd := bounded_image_on_compact K f hK hf
  have h_ev := extreme_value_on_compact K g hKne hK hg
  exact ⟨K, f, g, hKne, hKnt, hK, h_uc, h_bdd, h_ev.1, h_ev.2⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.uniform_continuous_on_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniform_continuous_on_compact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.bounded_image_on_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bounded_image_on_compact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.extreme_value_on_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extreme_value_on_compact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.global_compact_continuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms global_compact_continuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
