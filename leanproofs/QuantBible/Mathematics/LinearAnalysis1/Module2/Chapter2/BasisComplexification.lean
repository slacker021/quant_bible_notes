-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.ComplexVectorSpaceStructureOfComplexification

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 2 - Finite-Dimensional Vector Spaces
# Chapter: Chapter 2
# Target: Theorem: Basis Preservation under Complexification
# Markdown Proof: [[Proof of Basis Preservation under Complexification]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Ed., 2024,
  Chapter 9A (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The real vector space `V` is modeled with canonical Mathlib typeclasses `[AddCommGroup V]`
  and `[Module ℝ V]`. The complexification `Complexification V` and the canonical embedding
  `realEmbedding` ($u \mapsto u + i0_V$) are imported from
  `QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2`
  (`ComplexVectorSpaceStructureOfComplexification`).
  A basis of length $n \ge 0$ is expressed atomically via a tuple `v : Fin n → V` satisfying
  `Submodule.span ℝ (Set.range v) = ⊤` and `LinearIndependent ℝ v`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

open QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the complex scalar multiple of a real-embedded vector
$\lambda (v + i 0_V) = (\operatorname{Re} \lambda) v + i (\operatorname{Im} \lambda) v$.
-/
private lemma helper_smul_realEmbedding
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℂ) (u : V) :
    c • realEmbedding u = ⟨c.re • u, c.im • u⟩ := by
  ext
  · simp [realEmbedding]
  · simp [realEmbedding]

/--
Computes the real component of a finite complex linear combination of real-embedded vectors.
-/
private lemma helper_sum_smul_realEmbedding_re
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℂ) (v : Fin n → V) :
    (∑ k ∈ s, c k • realEmbedding (v k)).re = ∑ k ∈ s, (c k).re • v k := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, complexification_add_re,
      helper_smul_realEmbedding, ih]

/--
Computes the imaginary component of a finite complex linear combination of real-embedded vectors.
-/
private lemma helper_sum_smul_realEmbedding_im
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (s : Finset (Fin n)) (c : Fin n → ℂ) (v : Fin n → V) :
    (∑ k ∈ s, c k • realEmbedding (v k)).im = ∑ k ∈ s, (c k).im • v k := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, complexification_add_im,
      helper_smul_realEmbedding, ih]

/--
Expresses a finite complex linear combination of real-embedded vectors in component form.
-/
private lemma helper_sum_smul_realEmbedding
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (c : Fin n → ℂ) (v : Fin n → V) :
    ∑ k : Fin n, c k • realEmbedding (v k) =
      ⟨∑ k : Fin n, (c k).re • v k, ∑ k : Fin n, (c k).im • v k⟩ := by
  ext
  · exact helper_sum_smul_realEmbedding_re Finset.univ c v
  · exact helper_sum_smul_realEmbedding_im Finset.univ c v

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that if `v_1, ..., v_n` (`n ≥ 0`) is a basis of a real vector space `V`
(spanning and linearly independent over `ℝ`), then the embedded list
`v_1 + i0_V, ..., v_n + i0_V` is a basis of the complexification `Complexification V`
(spanning and linearly independent over `ℂ`).
-/
theorem basis_preservation_under_complexification
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ)
    (v : Fin n → V)
    (h_span : Submodule.span ℝ (Set.range v) = ⊤)
    (h_indep : LinearIndependent ℝ v) :
    Submodule.span ℂ (Set.range (fun k : Fin n => realEmbedding (v k))) = ⊤ ∧
      LinearIndependent ℂ (fun k : Fin n => realEmbedding (v k)) := by
  constructor
  · -- Milestone 1: Prove `ℂ`-spanning of the embedded tuple in `Complexification V`.
    rw [eq_top_iff]
    intro z _
    have h_u_mem : z.re ∈ Submodule.span ℝ (Set.range v) := by
      rw [h_span]
      trivial
    have h_v_mem : z.im ∈ Submodule.span ℝ (Set.range v) := by
      rw [h_span]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at h_u_mem h_v_mem
    obtain ⟨a, ha⟩ := h_u_mem
    obtain ⟨b, hb⟩ := h_v_mem
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k => ⟨a k, b k⟩, ?_⟩
    calc
      ∑ k : Fin n, (⟨a k, b k⟩ : ℂ) • realEmbedding (v k)
        = ⟨∑ k : Fin n, a k • v k, ∑ k : Fin n, b k • v k⟩ :=
            helper_sum_smul_realEmbedding (fun k => ⟨a k, b k⟩) v
      _ = ⟨z.re, z.im⟩ := by rw [ha, hb]
      _ = z := rfl
  · -- Milestone 2: Prove `ℂ`-linear independence of the embedded tuple in `Complexification V`.
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_comp :
        (⟨∑ k : Fin n, (c k).re • v k, ∑ k : Fin n, (c k).im • v k⟩ : Complexification V) = 0 := by
      rw [← helper_sum_smul_realEmbedding c v]
      exact hc
    have h_re : ∑ k : Fin n, (c k).re • v k = 0 := by
      have := congrArg Complexification.re h_comp
      simpa using this
    have h_im : ∑ k : Fin n, (c k).im • v k = 0 := by
      have := congrArg Complexification.im h_comp
      simpa using this
    rw [Fintype.linearIndependent_iff] at h_indep
    have ha_zero : ∀ k : Fin n, (c k).re = 0 := h_indep (fun k => (c k).re) h_re
    have hb_zero : ∀ k : Fin n, (c k).im = 0 := h_indep (fun k => (c k).im) h_im
    intro k
    exact Complex.ext (ha_zero k) (hb_zero k)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `basis_preservation_under_complexification` are jointly
satisfiable by the standard basis of `ℝ²` (`n = 2`), which is non-degenerate.
-/
lemma basis_preservation_under_complexification_witness :
    ∃ (v : Fin 2 → (Fin 2 → ℝ)),
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      LinearIndependent ℝ v ∧
      v 0 ≠ v 1 := by
  let v : Fin 2 → (Fin 2 → ℝ) := fun k => Pi.single k 1
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x, ?_⟩
    ext i
    simp [v, Pi.single_apply]
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h_i := congrFun hc i
    simpa [v, Pi.single_apply] using h_i
  · intro h_eq
    have h_0 := congrFun h_eq 0
    simp [v] at h_0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.basis_preservation_under_complexification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_preservation_under_complexification

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.basis_preservation_under_complexification_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_preservation_under_complexification_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
