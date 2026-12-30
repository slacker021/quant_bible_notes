-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Volume: Mathematics
# Chapter: Linear Analysis 1 - Module 8 - Chapter 2
# Target: Theorem: Existence of a Basis of Generalized Eigenvectors over ℂ
# Markdown Proof: [[Proof of Existence of a Basis of Generalized Eigenvectors over C]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.21
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  `[FiniteDimensional ℂ V]` encoding a finite-dimensional complex vector space.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

-- Zone 5: Primary Target Theorem
/--
Every linear operator `T` on a finite-dimensional complex vector space `V` admits a basis
indexed by `Fin (Module.finrank ℂ V)` consisting entirely of generalized eigenvectors of `T`.
Each basis vector `b i` is nonzero and satisfies `((T - μ • LinearMap.id) ^ k) (b i) = 0`
for some eigenvalue `μ : ℂ` and some integer `k ≥ 1`.
-/
theorem exists_basis_of_generalized_eigenvectors
    (V : Type*)
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
      ∀ i, b i ≠ 0 ∧ ∃ (μ : ℂ) (k : ℕ), 1 ≤ k ∧ ((T - μ • (1 : Module.End ℂ V)) ^ k) (b i) = 0 := by
  classical
  -- Milestone 1: Define the generating set of all vectors belonging to some generalized eigenspace.
  let s : Set V := ⋃ μ : ℂ, (T.maxGenEigenspace μ : Set V)
  -- Milestone 2: Over ℂ, the generalized eigenspaces span V.
  have h_span_s : Submodule.span ℂ s = ⊤ := by
    apply le_antisymm le_top
    rw [← Module.End.iSup_maxGenEigenspace_eq_top T]
    refine iSup_le fun μ v hv => ?_
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨μ, hv⟩)
  -- Milestone 3: Extract a maximal linearly independent subset t ⊆ s spanning V.
  obtain ⟨t, ht_sub, h_span_t, h_indep_t⟩ := exists_linearIndependent ℂ s
  have h_span_t_top : Submodule.span ℂ t = ⊤ := h_span_t.trans h_span_s
  -- Milestone 4: Form the basis indexed by t and reindex by Fin (finrank ℂ V).
  have h_range_span : Submodule.span ℂ (Set.range ((↑) : t → V)) = ⊤ := by
    simpa [Subtype.range_coe_subtype] using h_span_t_top
  let bt : Module.Basis t ℂ V := Module.Basis.mk h_indep_t (le_of_eq h_range_span.symm)
  have : Finite t := Module.Finite.finite_basis bt
  let : Fintype t := Fintype.ofFinite t
  have h_card : Fintype.card t = Module.finrank ℂ V := (Module.finrank_eq_card_basis bt).symm
  let e : t ≃ Fin (Module.finrank ℂ V) := Fintype.equivFinOfCardEq h_card
  let b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := bt.reindex e
  refine ⟨b, fun i => ?_⟩
  refine ⟨b.ne_zero i, ?_⟩
  -- Milestone 5: Show each basis vector lies in some generalized eigenspace with exponent k ≥ 1.
  have h_mem_t : b i ∈ t := by
    dsimp [b]
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact (e.symm i).property
  have h_mem_s : b i ∈ s := ht_sub h_mem_t
  obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp h_mem_s
  change b i ∈ T.maxGenEigenspace μ at hμ
  rw [Module.End.mem_maxGenEigenspace] at hμ
  obtain ⟨k, hk⟩ := hμ
  refine ⟨μ, max k 1, le_max_right k 1, ?_⟩
  have h_eq : max k 1 = (max k 1 - k) + k := by omega
  rw [h_eq, pow_add, mul_apply_eq_comp]
  have hk' : ((T - μ • (1 : Module.End ℂ V)) ^ k) (b i) = 0 := hk
  rw [hk', map_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `exists_basis_of_generalized_eigenvectors` are jointly
satisfiable by the non-diagonalizable Jordan block `T(x₀, x₁) = (x₀ + x₁, x₁)` on `ℂ²`.
-/
lemma exists_basis_of_generalized_eigenvectors_witness :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)),
      Module.finrank ℂ (Fin 2 → ℂ) = 2 ∧
      T ≠ LinearMap.id ∧
      ∃ (b : Module.Basis (Fin (Module.finrank ℂ (Fin 2 → ℂ))) ℂ (Fin 2 → ℂ)),
        ∀ i, b i ≠ 0 ∧ ∃ (μ : ℂ) (k : ℕ), 1 ≤ k ∧
          ((T - μ • (1 : Module.End ℂ (Fin 2 → ℂ))) ^ k) (b i) = 0 := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x i => if i = 0 then x 0 + x 1 else x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_assoc, add_left_comm, add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_add] }
  refine ⟨T, by simp, ?_, ?_⟩
  · intro h_eq
    have h_val := congrArg
      (fun f : Module.End ℂ (Fin 2 → ℂ) => f (fun i => if i = 1 then 1 else 0) 0) h_eq
    simp [T] at h_val
  · exact exists_basis_of_generalized_eigenvectors (Fin 2 → ℂ) T

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.exists_basis_of_generalized_eigenvectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_of_generalized_eigenvectors

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.exists_basis_of_generalized_eigenvectors_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_basis_of_generalized_eigenvectors_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
