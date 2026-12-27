-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 5
# Target: Proposition 1 and Proposition 2: Codimension-One Characterization of Hyperplanes
# Markdown Proof: [[Proof of Codimension-One Characterization of Hyperplanes]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3.E
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the results over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Shows that for any nonzero linear functional `φ : V →ₗ[𝔽] 𝔽` on an arbitrary
(not necessarily finite-dimensional) vector space `V`, the quotient space
`V ⧸ LinearMap.ker φ` is finite-dimensional of dimension `1`.
-/
theorem codimension_one_of_nonzero_functional
    (φ : V →ₗ[𝔽] 𝔽)
    (h_ne : φ ≠ 0) :
    Module.Finite 𝔽 (V ⧸ LinearMap.ker φ) ∧
      Module.finrank 𝔽 (V ⧸ LinearMap.ker φ) = 1 := by
  -- Milestone 1: Obtain `u ∈ V` with `φ u ≠ 0` and normalize `v₀ = (φ u)⁻¹ • u`.
  have h_exists_u : ∃ u : V, φ u ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply h_ne
    ext v
    exact h_all v
  rcases h_exists_u with ⟨u, hu_ne⟩
  let v₀ : V := (φ u)⁻¹ • u
  have h_phi_v0 : φ v₀ = 1 := by
    calc
      φ v₀ = φ ((φ u)⁻¹ • u) := rfl
      _ = (φ u)⁻¹ • φ u := φ.map_smul (φ u)⁻¹ u
      _ = (φ u)⁻¹ * φ u := smul_eq_mul _ _
      _ = 1 := inv_mul_cancel₀ hu_ne
  -- Milestone 2: Show `v₀ + ker φ` spans `V ⧸ ker φ`.
  let q₀ : V ⧸ LinearMap.ker φ := (LinearMap.ker φ).mkQ v₀
  have h_span : Submodule.span 𝔽 (Set.range (fun _ : Fin 1 => q₀)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      have h_mem_ker : v - φ v • v₀ ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]
        calc
          φ (v - φ v • v₀) = φ v - φ (φ v • v₀) := φ.map_sub v (φ v • v₀)
          _ = φ v - φ v • φ v₀ := by rw [φ.map_smul]
          _ = φ v - φ v * 1 := by rw [smul_eq_mul, h_phi_v0]
          _ = 0 := by ring
      have h_eq : (LinearMap.ker φ).mkQ v = φ v • q₀ := by
        have h_sub_zero : (LinearMap.ker φ).mkQ (v - φ v • v₀) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact h_mem_ker
        have h_diff : (LinearMap.ker φ).mkQ v - φ v • q₀ = 0 := by
          calc
            (LinearMap.ker φ).mkQ v - φ v • q₀
                = (LinearMap.ker φ).mkQ v - (LinearMap.ker φ).mkQ (φ v • v₀) := by
                  rw [LinearMap.map_smul]
            _ = (LinearMap.ker φ).mkQ (v - φ v • v₀) := (LinearMap.map_sub _ _ _).symm
            _ = 0 := h_sub_zero
        exact sub_eq_zero.mp h_diff
      rw [← Submodule.mkQ_apply, h_eq]
      exact Submodule.smul_mem _ (φ v) (Submodule.subset_span ⟨0, rfl⟩)
  -- Milestone 3: Show `(q₀)` is linearly independent via `φ`.
  have h_lin_indep : LinearIndependent 𝔽 (fun _ : Fin 1 => q₀) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h_zero : g 0 • q₀ = 0 := by
      simpa [Fin.sum_univ_one] using hg
    let φ_bar : (V ⧸ LinearMap.ker φ) →ₗ[𝔽] 𝔽 := (LinearMap.ker φ).liftQ φ le_rfl
    have h_apply : φ_bar (g 0 • q₀) = 0 := by
      rw [h_zero, map_zero]
    have h_g0 : g 0 = 0 := by
      calc
        g 0 = g 0 * 1 := by ring
        _ = g 0 * φ v₀ := by rw [h_phi_v0]
        _ = g 0 • φ_bar q₀ := by
          rw [smul_eq_mul]
          rfl
        _ = φ_bar (g 0 • q₀) := by rw [map_smul]
        _ = 0 := h_apply
    fin_cases i
    exact h_g0
  -- Milestone 4: Construct the basis of length `1` and conclude `finrank = 1`.
  let b : Module.Basis (Fin 1) 𝔽 (V ⧸ LinearMap.ker φ) :=
    Module.Basis.mk h_lin_indep (by rw [h_span])
  have h_fin : Module.Finite 𝔽 (V ⧸ LinearMap.ker φ) := Module.Finite.of_basis b
  have h_rank : Module.finrank 𝔽 (V ⧸ LinearMap.ker φ) = 1 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  exact ⟨h_fin, h_rank⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 1)
/--
Certifies that the hypotheses of `codimension_one_of_nonzero_functional` are
satisfied by the first-coordinate projection on `Fin 2 → ℝ`, with a nontrivial
ambient space and a nonzero proper kernel.
-/
lemma codimension_one_of_nonzero_functional_witness :
    ∃ (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      φ ≠ 0 ∧
      Nontrivial (Fin 2 → ℝ) ∧
      LinearMap.ker φ ≠ ⊥ ∧
      LinearMap.ker φ ≠ ⊤ := by
  let φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have h_ne : φ ≠ 0 := by
    intro h_zero
    have h1 : φ (fun _ => (1 : ℝ)) = 0 := by rw [h_zero]; rfl
    norm_num [φ] at h1
  have h_ker_ne_bot : LinearMap.ker φ ≠ ⊥ := by
    intro h_bot
    have h_mem : (fun i : Fin 2 => if i = 1 then (1 : ℝ) else 0) ∈ LinearMap.ker φ := by
      simp [φ, LinearMap.mem_ker]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h1 : (1 : ℝ) = 0 := by
      have := congrFun h_mem 1
      simp at this
    norm_num at h1
  have h_ker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro h_top
    have h_mem : (fun _ : Fin 2 => (1 : ℝ)) ∈ LinearMap.ker φ := by
      rw [h_top]
      trivial
    simp [φ, LinearMap.mem_ker] at h_mem
  exact ⟨φ, h_ne, inferInstance, h_ker_ne_bot, h_ker_ne_top⟩

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Shows that for any subspace `U` of an arbitrary (not necessarily
finite-dimensional) vector space `V` with `finrank 𝔽 (V ⧸ U) = 1`, there exists
a nonzero linear functional `φ : V →ₗ[𝔽] 𝔽` such that `LinearMap.ker φ = U`.
-/
theorem nonzero_functional_of_codimension_one
    (U : Submodule 𝔽 V)
    (h_rank : Module.finrank 𝔽 (V ⧸ U) = 1) :
    ∃ φ : V →ₗ[𝔽] 𝔽, φ ≠ 0 ∧ LinearMap.ker φ = U := by
  -- Milestone 1: Obtain a basis of `V ⧸ U` indexed by `Fin 1`.
  have : Module.Finite 𝔽 (V ⧸ U) := Module.finite_of_finrank_eq_succ h_rank
  let b : Module.Basis (Fin 1) 𝔽 (V ⧸ U) := Module.finBasisOfFinrankEq 𝔽 (V ⧸ U) h_rank
  -- Milestone 2: Construct `ψ : (V ⧸ U) →ₗ[𝔽] 𝔽` sending `b 0 ↦ 1`.
  let ψ : (V ⧸ U) →ₗ[𝔽] 𝔽 := b.constr 𝔽 (fun _ : Fin 1 => (1 : 𝔽))
  have h_psi_b0 : ψ (b 0) = 1 := by
    simp [ψ]
  -- Milestone 3: Verify that `LinearMap.ker ψ = ⊥`.
  have h_ker_psi : LinearMap.ker ψ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h_repr : x = b.repr x 0 • b 0 := by
      have h_sum := b.sum_repr x
      simpa [Fin.sum_univ_one] using h_sum.symm
    have h_c_zero : b.repr x 0 = 0 := by
      calc
        b.repr x 0 = b.repr x 0 * 1 := by ring
        _ = b.repr x 0 * ψ (b 0) := by rw [h_psi_b0]
        _ = b.repr x 0 • ψ (b 0) := (smul_eq_mul _ _).symm
        _ = ψ (b.repr x 0 • b 0) := (ψ.map_smul _ _).symm
        _ = ψ x := by rw [← h_repr]
        _ = 0 := hx
    rw [Submodule.mem_bot, h_repr, h_c_zero, zero_smul]
  -- Milestone 4: Define `φ := ψ ∘ U.mkQ` and verify `ker φ = U` and `φ ≠ 0`.
  let φ : V →ₗ[𝔽] 𝔽 := ψ.comp U.mkQ
  have h_ker_phi : LinearMap.ker φ = U := by
    ext v
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro hv
      have h_mem : U.mkQ v ∈ LinearMap.ker ψ := hv
      rw [h_ker_psi, Submodule.mem_bot, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h_mem
      exact h_mem
    · intro hv
      have h_zero : U.mkQ v = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hv
      rw [h_zero, map_zero]
  have h_phi_ne : φ ≠ 0 := by
    rcases Submodule.Quotient.mk_surjective U (b 0) with ⟨v₀, hv₀⟩
    intro h_zero
    have h1 : φ v₀ = 0 := by rw [h_zero]; rfl
    have h2 : φ v₀ = 1 := by
      calc
        φ v₀ = ψ (U.mkQ v₀) := rfl
        _ = ψ (b 0) := by rw [Submodule.mkQ_apply, hv₀]
        _ = 1 := h_psi_b0
    exact one_ne_zero (h2.symm.trans h1)
  exact ⟨φ, h_phi_ne, h_ker_phi⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 2)
/--
Certifies that the hypothesis of `nonzero_functional_of_codimension_one` is
satisfied by the kernel of the first-coordinate projection on `Fin 2 → ℝ`.
-/
lemma nonzero_functional_of_codimension_one_witness :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      Module.finrank ℝ ((Fin 2 → ℝ) ⧸ U) = 1 ∧
      Nontrivial (Fin 2 → ℝ) ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ := by
  rcases codimension_one_of_nonzero_functional_witness with ⟨φ, h_ne, h_nt, h_bot, h_top⟩
  have h_res := codimension_one_of_nonzero_functional φ h_ne
  exact ⟨LinearMap.ker φ, h_res.2, h_nt, h_bot, h_top⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.codimension_one_of_nonzero_functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_of_nonzero_functional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.codimension_one_of_nonzero_functional_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_of_nonzero_functional_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.nonzero_functional_of_codimension_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonzero_functional_of_codimension_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.nonzero_functional_of_codimension_one_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonzero_functional_of_codimension_one_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5
