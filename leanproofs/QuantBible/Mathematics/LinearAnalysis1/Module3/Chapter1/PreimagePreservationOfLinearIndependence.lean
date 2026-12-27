-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Proposition: Preimage Preservation of Linear Independence under Linear Maps
# Markdown Proof: [[Proof of Preimage Preservation of Linear Independence under Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3, Section 3A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽` is generalized from `ℝ` or `ℂ` to an arbitrary `[Field 𝔽]`, and the
  finite list `v₁, ..., vₘ` is represented as `v : Fin m → V`. Additional Lean-only technical
  typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem
/--
Establishes that if a linear map `T : V →ₗ[𝔽] W` maps a finite family `v : Fin m → V`
to a linearly independent family `T ∘ v` in `W`, then `v` is linearly independent in `V`.
-/
theorem preimage_preservation_of_linear_independence
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (m : ℕ)
    (v : Fin m → V)
    (h_lin_indep : LinearIndependent 𝔽 (T ∘ v)) :
    LinearIndependent 𝔽 v := by
  -- Boundary case (m = 0): the empty family is linearly independent.
  rcases Nat.eq_zero_or_pos m with rfl | _
  · exact linearIndependent_empty_type
  -- General case (m ≥ 1): show every vanishing linear combination has zero coefficients.
  · rw [Fintype.linearIndependent_iff]
    intro g h_sum
    -- Milestone 1: Apply T to the vanishing linear combination in V to obtain one in W.
    have h_mapped_sum : ∑ i : Fin m, g i • (T ∘ v) i = 0 := by
      calc
        ∑ i : Fin m, g i • (T ∘ v) i = ∑ i : Fin m, T (g i • v i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact (map_smul T (g i) (v i)).symm
        _ = T (∑ i : Fin m, g i • v i) := by
          exact (map_sum T (fun i => g i • v i) Finset.univ).symm
        _ = T 0 := by rw [h_sum]
        _ = 0 := map_zero T
    -- Milestone 2: Invoke linear independence of T ∘ v in W.
    exact Fintype.linearIndependent_iff.mp h_lin_indep g h_mapped_sum

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `preimage_preservation_of_linear_independence` are jointly
satisfiable by a non-injective linear map `T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` and two
vectors whose images are linearly independent in `Fin 2 → ℝ`.
-/
lemma preimage_preservation_of_linear_independence_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → (Fin 3 → ℝ)),
      LinearIndependent ℝ (T ∘ v) ∧
      ¬ Function.Injective T ∧
      (∀ i j : Fin 2, i ≠ j → v i ≠ v j) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else x 1
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  let v : Fin 2 → (Fin 3 → ℝ) :=
    fun i j =>
      if i = 0 then
        if j = 1 then 0 else 1
      else
        if j = 0 then 0 else 1
  refine ⟨T, v, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h_sum i
    have h0 := congr_fun h_sum 0
    have h1 := congr_fun h_sum 1
    fin_cases i
    · simpa [Fin.sum_univ_two, T, v] using h0
    · simpa [Fin.sum_univ_two, T, v] using h1
  · intro h_inj
    have h_eq : T (fun j => if j = 2 then (1 : ℝ) else 0) = T 0 := by
      ext i
      fin_cases i <;> simp [T]
    have h_vec := h_inj h_eq
    have h2 := congr_fun h_vec 2
    simp at h2
  · intro i j h_ne h_eq
    fin_cases i <;> fin_cases j
    · exact absurd rfl h_ne
    · have h0 := congr_fun h_eq 0
      simp [v] at h0
    · have h0 := congr_fun h_eq 0
      simp [v] at h0
    · exact absurd rfl h_ne

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.preimage_preservation_of_linear_independence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_preservation_of_linear_independence

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.preimage_preservation_of_linear_independence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_preservation_of_linear_independence_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
