import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Theorem: Compactness of a Closed m-Dimensional Interval
# Markdown Proof: [[Proof of the Compactness of a Closed m-Dimensional Interval]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 2.40
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

open Set

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Identifies a closed `m`-dimensional interval in `EuclideanSpace ℝ (Fin m)` as the image
of the product of closed real intervals under the canonical map `WithLp.toLp 2`.
-/
private lemma image_univ_pi_Icc_eq
    {m : ℕ}
    (a b : Fin m → ℝ) :
    (WithLp.toLp 2) '' (Set.univ.pi fun i => Set.Icc (a i) (b i)) =
      {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ≤ x i ∧ x i ≤ b i} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (Set.mem_univ i)
  · intro hx
    refine ⟨WithLp.ofLp x, ?_, rfl⟩
    intro i _
    exact hx i

-- Zone 5: Primary Target Theorem
/--
Establishes that every closed `m`-dimensional interval
`I = {x ∈ ℝ^m | a i ≤ x i ≤ b i for all i}` is compact in `EuclideanSpace ℝ (Fin m)`.
-/
theorem closed_interval_compact
    {m : ℕ}
    (a b : Fin m → ℝ)
    (h_le : ∀ i : Fin m, a i ≤ b i) :
    IsCompact {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ≤ x i ∧ x i ≤ b i} := by
  have _ := h_le
  rw [← image_univ_pi_Icc_eq a b]
  have h_pi_compact : IsCompact (Set.univ.pi fun i : Fin m => Set.Icc (a i) (b i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  exact h_pi_compact.image (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `closed_interval_compact` are satisfiable
by the unit interval `[0, 1]` in `EuclideanSpace ℝ (Fin 1)`, which is non-empty
and non-trivial.
-/
lemma closed_interval_compact_witness :
    ∃ (a b : Fin 1 → ℝ),
      (∀ i : Fin 1, a i ≤ b i) ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, a i ≤ x i ∧ x i ≤ b i} ∧
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, a i ≤ x i ∧ x i ≤ b i}.Nonempty ∧
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, a i ≤ x i ∧ x i ≤ b i}.Nontrivial := by
  let a : Fin 1 → ℝ := fun _ => 0
  let b : Fin 1 → ℝ := fun _ => 1
  have h_le : ∀ i : Fin 1, a i ≤ b i := fun _ => by norm_num [a, b]
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hx₀ : x₀ ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, a i ≤ x i ∧ x i ≤ b i} := by
    intro i
    simp [x₀, a, b]
  have hx₁ : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, a i ≤ x i ∧ x i ≤ b i} := by
    intro i
    simp [x₁, a, b]
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  exact ⟨a, b, h_le, closed_interval_compact a b h_le, ⟨x₀, hx₀⟩, ⟨x₀, hx₀, x₁, hx₁, h_ne⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.closed_interval_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_interval_compact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.closed_interval_compact_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_interval_compact_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
