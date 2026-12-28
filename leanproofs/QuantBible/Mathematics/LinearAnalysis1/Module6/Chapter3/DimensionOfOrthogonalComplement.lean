-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 3 - Orthogonal Complements and Minimization Problems
# Target: Proposition: Dimension of the Orthogonal Complement
# Markdown Proof: [[Proof of Dimension of the Orthogonal Complement]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 6.50
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]` encode the scalar field
  `𝔽 ∈ {ℝ, ℂ}` and the finite-dimensional inner product space `V` over `𝔽`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For any subspace `U` of a finite-dimensional inner product space `V` over
`𝕜 ∈ {ℝ, ℂ}`, the dimension of its orthogonal complement satisfies
`dim Uᗮ = dim V - dim U`.
-/
theorem dimension_of_orthogonal_complement
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (U : Submodule 𝕜 V) :
    Module.finrank 𝕜 Uᗮ = Module.finrank 𝕜 V - Module.finrank 𝕜 U := by
  -- Milestone 1: Direct-sum decomposition yields dim U + dim Uᗮ = dim V.
  have h_sum : Module.finrank 𝕜 U + Module.finrank 𝕜 Uᗮ = Module.finrank 𝕜 V :=
    Submodule.finrank_add_finrank_orthogonal U
  -- Milestone 2: Subtract dim U from both sides (explicitly guarded on ℕ).
  have h_le : Module.finrank 𝕜 U ≤ Module.finrank 𝕜 V := by
    omega
  exact Nat.eq_sub_of_add_eq' h_sum

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `dimension_of_orthogonal_complement` are jointly
satisfiable by `V = ℝ³` and `U = span {e₀, e₁}` with `dim U = 2`,
`dim Uᗮ = 1`, and `dim V = 3`.
-/
lemma dimension_of_orthogonal_complement_witness :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      Module.finrank ℝ U = 2 ∧
      Module.finrank ℝ Uᗮ = 1 ∧
      Module.finrank ℝ Uᗮ =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ U := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {b 0, b 1}
  have h_dim_V : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    simp
  have h_lin : LinearIndependent ℝ ![b 0, b 1] := by
    have h_inj : Function.Injective (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 3)) := by
      intro i j hij
      ext
      exact congrArg (Fin.val : Fin 3 → ℕ) hij
    have h_comp := b.toBasis.linearIndependent.comp
      (fun i : Fin 2 => (⟨i.val, by omega⟩ : Fin 3)) h_inj
    convert h_comp using 1
    ext i
    fin_cases i <;> rfl
  have h_range : Set.range ![b 0, b 1] = ({b 0, b 1} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    simp [or_comm]
  have h_dim_U : Module.finrank ℝ U = 2 := by
    rw [show U = Submodule.span ℝ (Set.range ![b 0, b 1]) by rw [h_range]]
    rw [finrank_span_eq_card h_lin]
    simp
  have h_eq : Module.finrank ℝ Uᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ U :=
    dimension_of_orthogonal_complement U
  have h_dim_Uperp : Module.finrank ℝ Uᗮ = 1 := by
    rw [h_eq, h_dim_V, h_dim_U]
  exact ⟨U, h_dim_V, h_dim_U, h_dim_Uperp, h_eq⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.dimension_of_orthogonal_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_orthogonal_complement

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.dimension_of_orthogonal_complement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_orthogonal_complement_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3
