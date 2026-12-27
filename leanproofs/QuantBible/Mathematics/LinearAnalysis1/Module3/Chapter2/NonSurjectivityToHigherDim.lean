import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 2 - Null Spaces and Ranges
# Target: Theorem: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces
# Markdown Proof: [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.22
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`, `[FiniteDimensional 𝔽 V]`, `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that no linear map `T : V →ₗ[𝔽] W` from a finite-dimensional vector space
into a strictly higher-dimensional finite-dimensional vector space can be surjective.
-/
theorem non_surjectivity_to_higher_dim
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    [FiniteDimensional 𝔽 V]
    [FiniteDimensional 𝔽 W]
    (h_dim : Module.finrank 𝔽 V < Module.finrank 𝔽 W)
    (T : V →ₗ[𝔽] W) :
    ¬ Function.Surjective T := by
  -- Milestone 1: Apply the Fundamental Theorem of Linear Maps (rank-nullity).
  have h_rn :
      Module.finrank 𝔽 (LinearMap.range T) + Module.finrank 𝔽 (LinearMap.ker T) =
        Module.finrank 𝔽 V :=
    LinearMap.finrank_range_add_finrank_ker T
  -- Milestone 2: Deduce that the dimension of the range is strictly less than that of W.
  have h_range_le : Module.finrank 𝔽 (LinearMap.range T) ≤ Module.finrank 𝔽 V := by
    omega
  have h_range_lt : Module.finrank 𝔽 (LinearMap.range T) < Module.finrank 𝔽 W :=
    lt_of_le_of_lt h_range_le h_dim
  -- Milestone 3: Assume surjectivity for contradiction and equate range dimension to dim W.
  intro h_surj
  have h_range_top : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.mpr h_surj
  have h_range_eq_W : Module.finrank 𝔽 (LinearMap.range T) = Module.finrank 𝔽 W := by
    rw [h_range_top]
    exact finrank_top 𝔽 W
  exact (ne_of_lt h_range_lt) h_range_eq_W

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `non_surjectivity_to_higher_dim` are jointly satisfiable
by the explicit inclusion `T : ℝ² →ₗ[ℝ] ℝ³`, `T(x₁, x₂) = (x₁, x₂, 0)`, which satisfies
`dim ℝ² = 2 < 3 = dim ℝ³` and omits `(0, 0, 1)` from its range.
-/
lemma non_surjectivity_to_higher_dim_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ (Fin 3 → ℝ) ∧
      (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ∉ Set.range T := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_⟩
  · simp
  · rintro ⟨x, hx⟩
    have h2 : (T x) 2 = (1 : ℝ) := by
      simpa using congr_fun hx 2
    simp [T] at h2

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_surjectivity_to_higher_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_surjectivity_to_higher_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.non_surjectivity_to_higher_dim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_surjectivity_to_higher_dim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
