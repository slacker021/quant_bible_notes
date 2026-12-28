-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 2
# Target: Norm Equivalence and Metric Completeness of Finite-Dimensional Inner Product Spaces
# Markdown Proof:
  [[Proof of Norm Equivalence and Metric Completeness of Finite-Dimensional Inner Product Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Part 1 takes two `InnerProductSpace.Core 𝕜 V` structures on a finite-dimensional vector
  space `V` over `𝕜` and bounds `coreNorm I₁ v ≤ c * coreNorm I₂ v` for some `c > 0`.
  Part 2 verifies the four metric axioms for `d u v := ‖u - v‖` in an arbitrary inner
  product space. Part 3 proves metric completeness (`CauchySeq` convergence) of any
  finite-dimensional inner product space. Part 4 proves that every finite-dimensional
  subspace of an arbitrary inner product space is closed.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open Filter Topology

-- Zone 3: Auxiliary Definitions & Helpers

/-- Induced norm `‖v‖ := √(Re ⟨v, v⟩)` associated to an inner product structure `I`. -/
noncomputable def coreNorm {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (I : InnerProductSpace.Core 𝕜 V) (v : V) : ℝ :=
  Real.sqrt (RCLike.re (I.inner v v))

private lemma coreNorm_eq_norm {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (I : InnerProductSpace.Core 𝕜 V) (v : V) :
    coreNorm I v = @norm V (@NormedAddCommGroup.toNorm V (I.toNormedAddCommGroup)) v := by
  let _ : InnerProductSpace.Core 𝕜 V := I
  rfl

private lemma coreNorm_pos_of_ne_zero {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (I : InnerProductSpace.Core 𝕜 V) {v : V} (hv : v ≠ 0) :
    0 < coreNorm I v := by
  rw [coreNorm_eq_norm]
  let _ : NormedAddCommGroup V := I.toNormedAddCommGroup
  exact norm_pos_iff.mpr hv

private lemma coreNorm_smul {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (I : InnerProductSpace.Core 𝕜 V) (a : 𝕜) (v : V) :
    coreNorm I (a • v) = ‖a‖ * coreNorm I v := by
  simp only [coreNorm_eq_norm]
  let _ : NormedAddCommGroup V := I.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore I.toCore
  exact norm_smul a v

private lemma coreNorm_sum_le {𝕜 V ι : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (I : InnerProductSpace.Core 𝕜 V) (s : Finset ι) (f : ι → V) :
    coreNorm I (∑ k ∈ s, f k) ≤ ∑ k ∈ s, coreNorm I (f k) := by
  simp only [coreNorm_eq_norm]
  let _ : NormedAddCommGroup V := I.toNormedAddCommGroup
  exact norm_sum_le s f

-- Zone 5: Primary Target Theorems

/--
Part 1 (Norm Equivalence Bound for Inner Products in Finite Dimensions):
If `I₁` and `I₂` are two inner products on a finite-dimensional vector space `V` over `𝕜`,
there exists a positive real constant `c > 0` such that `‖v‖₁ ≤ c * ‖v‖₂` for all `v : V`.
-/
theorem norm_equivalence_bound
    {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (I₁ I₂ : InnerProductSpace.Core 𝕜 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : V, coreNorm I₁ v ≤ c * coreNorm I₂ v := by
  by_cases hdim : Module.finrank 𝕜 V = 0
  · refine ⟨1, one_pos, fun v => ?_⟩
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    have h1 : coreNorm I₁ 0 = 0 := by
      rw [coreNorm_eq_norm]
      let _ : NormedAddCommGroup V := I₁.toNormedAddCommGroup
      exact norm_zero
    have h2 : coreNorm I₂ 0 = 0 := by
      rw [coreNorm_eq_norm]
      let _ : NormedAddCommGroup V := I₂.toNormedAddCommGroup
      exact norm_zero
    rw [h1, h2, mul_zero]
  · let n := Module.finrank 𝕜 V
    have hn : 0 < n := Nat.pos_of_ne_zero hdim
    let _ : NormedAddCommGroup V := I₂.toNormedAddCommGroup
    let _ : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore I₂.toCore
    let e : OrthonormalBasis (Fin n) 𝕜 V := stdOrthonormalBasis 𝕜 V
    let c : ℝ := Real.sqrt (∑ k : Fin n, (coreNorm I₁ (e k)) ^ 2)
    have hsum_pos : 0 < ∑ k : Fin n, (coreNorm I₁ (e k)) ^ 2 := by
      apply Finset.sum_pos
      · intro k _
        have hne : e k ≠ 0 := by
          intro h0
          have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
          rw [h0, norm_zero] at h1
          exact zero_ne_one h1
        exact sq_pos_of_pos (coreNorm_pos_of_ne_zero I₁ hne)
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨c, Real.sqrt_pos.mpr hsum_pos, fun v => ?_⟩
    have hfourier : v = ∑ k : Fin n, (@inner 𝕜 V _ (e k) v) • e k := (e.sum_repr' v).symm
    have h1 : coreNorm I₁ v ≤ ∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k) := by
      calc coreNorm I₁ v
          = coreNorm I₁ (∑ k : Fin n, (@inner 𝕜 V _ (e k) v) • e k) := by rw [← hfourier]
        _ ≤ ∑ k : Fin n, coreNorm I₁ ((@inner 𝕜 V _ (e k) v) • e k) := coreNorm_sum_le I₁ _ _
        _ = ∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k) := by
            refine Finset.sum_congr rfl fun k _ => coreNorm_smul I₁ _ _
    have hcs :
        (∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k)) ^ 2 ≤
          (∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ ^ 2) *
          (∑ k : Fin n, (coreNorm I₁ (e k)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => ‖@inner 𝕜 V _ (e k) v‖) (fun k => coreNorm I₁ (e k))
    have hparseval : ∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ ^ 2 = (coreNorm I₂ v) ^ 2 := by
      rw [coreNorm_eq_norm]
      simpa using e.sum_sq_norm_inner_right v
    have hsq :
        (∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k)) ^ 2 ≤
          (c * coreNorm I₂ v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsum_pos.le, mul_comm]
      rw [← hparseval]
      exact hcs
    have hnonneg : 0 ≤ c * coreNorm I₂ v := by
      rw [coreNorm_eq_norm]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
    have h2 : ∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k) ≤ c * coreNorm I₂ v := by
      nlinarith [sq_nonneg (∑ k : Fin n, ‖@inner 𝕜 V _ (e k) v‖ * coreNorm I₁ (e k) -
        c * coreNorm I₂ v)]
    exact h1.trans h2

/--
Part 2 (Verification of the Metric Axioms for `d u v := ‖u - v‖`):
In any inner product space `V` over `𝕜`, the induced distance `d u v := ‖u - v‖` satisfies
nonnegativity, definiteness, symmetry, and the triangle inequality.
-/
theorem metric_axioms_of_inner
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) :
    0 ≤ ‖u - v‖ ∧
    (‖u - v‖ = 0 ↔ u = v) ∧
    ‖v - u‖ = ‖u - v‖ ∧
    ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
  refine ⟨norm_nonneg _, ?_, norm_sub_rev v u, ?_⟩
  · exact norm_sub_eq_zero_iff
  · calc ‖u - w‖
        = ‖(u - v) + (v - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖u - v‖ + ‖v - w‖ := norm_add_le (u - v) (v - w)

/--
Part 3 (Completeness of `(V, d)` When `V` Is Finite-Dimensional):
Every Cauchy sequence in a finite-dimensional inner product space converges to a limit in `V`.
-/
theorem cauchy_seq_tendsto_of_finiteDimensional
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (u : ℕ → V) (hu : CauchySeq u) :
    ∃ v : V, Tendsto u atTop (nhds v) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  exact cauchySeq_tendsto_of_complete hu

/--
Part 4 (Closedness of Finite-Dimensional Subspaces in Arbitrary Inner Product Spaces):
Every finite-dimensional subspace `U` of an arbitrary inner product space `V` over `𝕜`
is closed in `(V, d)`.
-/
theorem isClosed_finiteDimensional_submodule
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] :
    IsClosed (U : Set V) := by
  exact Submodule.isClosed_of_finiteDimensional U

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Non-vacuity witness certifying that all four parts hold simultaneously on
`EuclideanSpace ℝ (Fin 2)` with the standard Euclidean inner product and the
1-dimensional subspace `ℝ ∙ e₀`.
-/
lemma norm_equivalence_and_completeness_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let U : Submodule ℝ V := Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    (∃ c : ℝ, 0 < c ∧ ∀ v : V,
      coreNorm (@InnerProductSpace.toCore ℝ V _ _ _) v ≤
        c * coreNorm (@InnerProductSpace.toCore ℝ V _ _ _) v) ∧
    (∀ u v w : V,
      0 ≤ ‖u - v‖ ∧ (‖u - v‖ = 0 ↔ u = v) ∧ ‖v - u‖ = ‖u - v‖ ∧ ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖) ∧
    (∀ s : ℕ → V, CauchySeq s → ∃ v : V, Tendsto s atTop (nhds v)) ∧
    IsClosed (U : Set V) := by
  intro V U
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact norm_equivalence_bound _ _
  · exact metric_axioms_of_inner (𝕜 := ℝ)
  · exact cauchy_seq_tendsto_of_finiteDimensional (𝕜 := ℝ)
  · exact isClosed_finiteDimensional_submodule U

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.norm_equivalence_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_equivalence_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.metric_axioms_of_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metric_axioms_of_inner

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.cauchy_seq_tendsto_of_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_seq_tendsto_of_finiteDimensional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.isClosed_finiteDimensional_submodule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_finiteDimensional_submodule

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.norm_equivalence_and_completeness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_equivalence_and_completeness_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
