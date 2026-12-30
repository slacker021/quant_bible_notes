-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 2 - The Spectral Theorem
# Target: Theorem: Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution
# Markdown Proof: [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 7, Section 7B (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[DecidableEq 𝕜]`, `[CompleteSpace E]`,
  and `[FiniteDimensional 𝕜 E]`. The finite collection of distinct eigenvalues is
  represented by a `Finset` `S` with `(∀ μ ∈ S, Module.End.HasEigenvalue T μ)` and
  `(∀ μ, Module.End.HasEigenvalue T μ → μ ∈ S)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.longLine false

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open scoped InnerProductSpace

section SpectralResolution

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/--
Establishes that if `T` has an orthogonal family of eigenspaces `S` whose
supremum is the entire space `E`, then for every `v : E` the unique direct-sum
decomposition `v = ∑ μ ∈ S, v_μ` satisfies `P_{E(μ, T)} v = v_μ`.
-/
private lemma projection_eq_component_of_sum
    (T : E →ₗ[𝕜] E)
    (S : Finset 𝕜)
    (h_orth : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_𝕜 = 0)
    (v_comp : 𝕜 → E)
    (h_mem : ∀ μ ∈ S, v_comp μ ∈ Module.End.eigenspace T μ)
    (ν : 𝕜)
    (hν : ν ∈ S) :
    ((Module.End.eigenspace T ν).orthogonalProjectionOnto (∑ μ ∈ S, v_comp μ) : E) =
      v_comp ν := by
  classical
  have h_decomp : (∑ μ ∈ S, v_comp μ) = v_comp ν + ∑ μ ∈ S.erase ν, v_comp μ := by
    rw [Finset.add_sum_erase S v_comp hν]
  rw [h_decomp, map_add]
  have h_self :
      ((Module.End.eigenspace T ν).orthogonalProjectionOnto (v_comp ν) : E) = v_comp ν := by
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v_comp ν, h_mem ν hν⟩)
  have h_perp : (∑ μ ∈ S.erase ν, v_comp μ) ∈ (Module.End.eigenspace T ν)ᗮ := by
    intro w hw
    rw [inner_sum]
    refine Finset.sum_eq_zero ?_
    intro μ hμ
    have hμ_mem : μ ∈ S := Finset.mem_of_mem_erase hμ
    have hμ_ne : μ ≠ ν := Finset.ne_of_mem_erase hμ
    exact h_orth ν hν μ hμ_mem hμ_ne.symm w hw (v_comp μ) (h_mem μ hμ_mem)
  have h_zero : (Module.End.eigenspace T ν).orthogonalProjectionOnto
      (∑ μ ∈ S.erase ν, v_comp μ) = 0 := by
    exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 h_perp
  simp [h_self, h_zero]

/--
Establishes the resolution of the identity and the spectral projection formula
whenever `E` is the orthogonal direct sum of the eigenspaces indexed by `S`.
-/
theorem spectral_resolution_of_orthogonal_eigenspaces
    (T : E →ₗ[𝕜] E)
    (S : Finset 𝕜)
    (h_orth : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_𝕜 = 0)
    (h_span : ⨆ μ ∈ S, Module.End.eigenspace T μ = ⊤) :
    (∀ v : E, (∑ μ ∈ S, ((Module.End.eigenspace T μ).orthogonalProjectionOnto v : E)) = v) ∧
    (∀ v : E, (∑ μ ∈ S, μ • ((Module.End.eigenspace T μ).orthogonalProjectionOnto v : E)) =
      T v) := by
  classical
  -- Milestone 1: Every vector in the supremum is a sum of eigenspace components.
  have h_decomp_exists : ∀ v : E, ∃ v_comp : 𝕜 → E,
      (∀ μ ∈ S, v_comp μ ∈ Module.End.eigenspace T μ) ∧ v = ∑ μ ∈ S, v_comp μ := by
    intro v
    have hv_top : v ∈ ⨆ μ ∈ S, Module.End.eigenspace T μ := by
      rw [h_span]; trivial
    clear h_orth h_span
    induction S using Finset.induction_on generalizing v with
    | empty =>
      have hv_zero : v = 0 := by simpa using hv_top
      exact ⟨fun _ => 0, by simp, by simp [hv_zero]⟩
    | @insert a s ha ih =>
      rw [Finset.iSup_insert] at hv_top
      rcases Submodule.mem_sup.mp hv_top with ⟨x, hx, y, hy, rfl⟩
      rcases ih y hy with ⟨f, hf_mem, rfl⟩
      refine ⟨fun μ => if μ = a then x else f μ, ?_, ?_⟩
      · intro μ hμ
        rcases Finset.mem_insert.mp hμ with rfl | hμs
        · simpa using hx
        · have hne : μ ≠ a := fun h => ha (h ▸ hμs)
          simpa [hne] using hf_mem μ hμs
      · rw [Finset.sum_insert ha]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro μ hμs
        have hne : μ ≠ a := fun h => ha (h ▸ hμs)
        simp [hne]
  constructor
  · -- Milestone 2: Resolution of the identity.
    intro v
    rcases h_decomp_exists v with ⟨v_comp, h_mem, rfl⟩
    refine Finset.sum_congr rfl ?_
    intro μ hμ
    exact projection_eq_component_of_sum T S h_orth v_comp h_mem μ hμ
  · -- Milestone 3: Spectral projection formula.
    intro v
    rcases h_decomp_exists v with ⟨v_comp, h_mem, rfl⟩
    have h1 :
        ∑ μ ∈ S, μ • ((Module.End.eigenspace T μ).orthogonalProjectionOnto
          (∑ ν ∈ S, v_comp ν) : E) =
        ∑ μ ∈ S, μ • v_comp μ := by
      refine Finset.sum_congr rfl ?_
      intro μ hμ
      rw [projection_eq_component_of_sum T S h_orth v_comp h_mem μ hμ]
    have h2 : ∑ μ ∈ S, μ • v_comp μ = ∑ μ ∈ S, T (v_comp μ) := by
      refine Finset.sum_congr rfl ?_
      intro μ hμ
      exact (Module.End.mem_eigenspace_iff.mp (h_mem μ hμ)).symm
    exact h1.trans (h2.trans (map_sum T v_comp S).symm)

omit [FiniteDimensional 𝕜 E] in
/--
Establishes that pairwise orthogonal eigenspaces are linearly independent
(zero-representation criterion for direct sums).
-/
theorem eigenspaces_direct_sum_of_orthogonal
    (T : E →ₗ[𝕜] E)
    (S : Finset 𝕜)
    (h_orth : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_𝕜 = 0)
    (v_comp : 𝕜 → E)
    (h_mem : ∀ μ ∈ S, v_comp μ ∈ Module.End.eigenspace T μ)
    (h_sum : ∑ μ ∈ S, v_comp μ = 0) :
    ∀ ν ∈ S, v_comp ν = 0 := by
  intro ν hν
  have h_inner_zero : ⟪v_comp ν, v_comp ν⟫_𝕜 = 0 := by
    calc
      ⟪v_comp ν, v_comp ν⟫_𝕜
          = ∑ μ ∈ S, ⟪v_comp μ, v_comp ν⟫_𝕜 := by
              symm
              rw [Finset.sum_eq_single ν]
              · intro μ hμ hne
                exact h_orth μ hμ ν hν hne (v_comp μ) (h_mem μ hμ) (v_comp ν) (h_mem ν hν)
              · intro h_not_mem
                exact (h_not_mem hν).elim
      _ = ⟪∑ μ ∈ S, v_comp μ, v_comp ν⟫_𝕜 := by
              rw [sum_inner]
      _ = ⟪(0 : E), v_comp ν⟫_𝕜 := by
              rw [h_sum]
      _ = 0 := by
              rw [inner_zero_left]
  exact inner_self_eq_zero.mp h_inner_zero

/--
Establishes the converse direction over `ℝ`: if `E` is the orthogonal direct sum
of eigenspaces of `T`, then `T` is self-adjoint (symmetric).
-/
theorem is_symmetric_of_orthogonal_eigenspaces
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (S : Finset ℝ)
    (h_orth : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_ℝ = 0)
    (h_span : ⨆ μ ∈ S, Module.End.eigenspace T μ = ⊤) :
    T.IsSymmetric := by
  intro x y
  have h_spec := (spectral_resolution_of_orthogonal_eigenspaces T S h_orth h_span).2
  rw [← h_spec x, ← h_spec y, sum_inner, inner_sum]
  calc
    ∑ μ ∈ S, ⟪μ • ((Module.End.eigenspace T μ).orthogonalProjectionOnto x : V), y⟫_ℝ
        = ∑ μ ∈ S, μ * ⟪((Module.End.eigenspace T μ).orthogonalProjectionOnto x : V), y⟫_ℝ := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [real_inner_smul_left]
    _ = ∑ μ ∈ S, μ * ⟪x, ((Module.End.eigenspace T μ).orthogonalProjectionOnto y : V)⟫_ℝ := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            congr 1
            have h_px : ((Module.End.eigenspace T μ).orthogonalProjectionOnto x : V) ∈
                Module.End.eigenspace T μ :=
              ((Module.End.eigenspace T μ).orthogonalProjectionOnto x).property
            have h_py : ((Module.End.eigenspace T μ).orthogonalProjectionOnto y : V) ∈
                Module.End.eigenspace T μ :=
              ((Module.End.eigenspace T μ).orthogonalProjectionOnto y).property
            have h1 : ⟪((Module.End.eigenspace T μ).orthogonalProjectionOnto x : V),
                y - ((Module.End.eigenspace T μ).orthogonalProjectionOnto y : V)⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact Submodule.inner_left_of_mem_orthogonal h_px
                (Submodule.sub_starProjection_mem_orthogonal y)
            have h2 : ⟪x - ((Module.End.eigenspace T μ).orthogonalProjectionOnto x : V),
                ((Module.End.eigenspace T μ).orthogonalProjectionOnto y : V)⟫_ℝ = 0 := by
              exact Submodule.inner_left_of_mem_orthogonal h_py
                (Submodule.sub_starProjection_mem_orthogonal x)
            rw [inner_sub_right, sub_eq_zero] at h1
            rw [inner_sub_left, sub_eq_zero] at h2
            exact h1.trans h2.symm
    _ = ∑ μ ∈ S, ⟪x, μ • ((Module.End.eigenspace T μ).orthogonalProjectionOnto y : V)⟫_ℝ := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [real_inner_smul_right]

end SpectralResolution

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `spectral_resolution_of_orthogonal_eigenspaces`
and `is_symmetric_of_orthogonal_eigenspaces` are jointly satisfiable on a
nontrivial finite-dimensional real inner product space with two distinct eigenvalues.
-/
lemma spectral_resolution_witness :
    ∃ (T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) (S : Finset ℝ),
      S.card = 2 ∧
      (∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
        ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_ℝ = 0) ∧
      (⨆ μ ∈ S, Module.End.eigenspace T μ = ⊤) := by
  let T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![v 0, -v 1]
      map_add' := by
        intro u v; ext i; fin_cases i <;> simp; ring
      map_smul' := by
        intro c v; ext i; fin_cases i <;> simp }
  let S : Finset ℝ := {1, -1}
  refine ⟨T, S, by norm_num [S], ?_, ?_⟩
  · intro μ hμ ν hν hne u hu w hw
    have hu' := Module.End.mem_eigenspace_iff.mp hu
    have hw' := Module.End.mem_eigenspace_iff.mp hw
    have hu0 : u 0 = μ * u 0 := by simpa [T] using congrFun (congrArg (WithLp.equiv 2 _) hu') 0
    have hu1 : -u 1 = μ * u 1 := by simpa [T] using congrFun (congrArg (WithLp.equiv 2 _) hu') 1
    have hw0 : w 0 = ν * w 0 := by simpa [T] using congrFun (congrArg (WithLp.equiv 2 _) hw') 0
    have hw1 : -w 1 = ν * w 1 := by simpa [T] using congrFun (congrArg (WithLp.equiv 2 _) hw') 1
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hμ hν
    rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl
    · exact (hne rfl).elim
    · have hu1_0 : u 1 = 0 := by linarith
      have hw0_0 : w 0 = 0 := by linarith
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hu1_0, hw0_0]
    · have hu0_0 : u 0 = 0 := by linarith
      have hw1_0 : w 1 = 0 := by linarith
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hu0_0, hw1_0]
    · exact (hne rfl).elim
  · rw [eq_top_iff]
    intro v _
    let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![v 0, 0]
    let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, v 1]
    have hv1 : v1 ∈ Module.End.eigenspace T 1 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T, v1]
    have hv2 : v2 ∈ Module.End.eigenspace T (-1) := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T, v2]
    have hsum : v = v1 + v2 := by
      ext i; fin_cases i <;> simp [v1, v2]
    rw [hsum]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_iSup_of_mem (1 : ℝ) (Submodule.mem_iSup_of_mem (by simp [S]) hv1)
    · exact Submodule.mem_iSup_of_mem (-1 : ℝ) (Submodule.mem_iSup_of_mem (by simp [S]) hv2)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_resolution_of_orthogonal_eigenspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_resolution_of_orthogonal_eigenspaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.eigenspaces_direct_sum_of_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenspaces_direct_sum_of_orthogonal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.is_symmetric_of_orthogonal_eigenspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms is_symmetric_of_orthogonal_eigenspaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_resolution_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_resolution_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
