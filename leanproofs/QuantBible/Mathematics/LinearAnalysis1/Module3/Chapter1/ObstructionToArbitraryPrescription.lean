-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Proposition: Obstruction to Arbitrary Prescription on Linearly Dependent Lists
# Markdown Proof: [[Proof of Obstruction to Arbitrary Prescription on Linearly Dependent Lists]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3A
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem
/--
Establishes that if `v : Fin m → V` is a linearly dependent list in a vector space `V`
over a field `𝔽` and `W` is a nonzero vector space over `𝔽`, then there exists a target
list `w : Fin m → W` such that no linear map `T : V →ₗ[𝔽] W` satisfies `T (v k) = w k`
for all `k : Fin m`.
-/
theorem obstruction_to_arbitrary_prescription
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    (m : ℕ)
    (v : Fin m → V)
    (h_W : ∃ w : W, w ≠ 0)
    (h_dep : ¬ LinearIndependent 𝔽 v) :
    ∃ w : Fin m → W, ¬ ∃ T : V →ₗ[𝔽] W, ∀ k : Fin m, T (v k) = w k := by
  classical
  -- Milestone 1: Select a nonzero target vector in `W`.
  rcases h_W with ⟨w₀, hw₀⟩
  -- Milestone 2: Extract a nontrivial linear relation `∑ k, a k • v k = 0`.
  rw [Fintype.not_linearIndependent_iff] at h_dep
  rcases h_dep with ⟨a, h_sum, ⟨r, har⟩⟩
  -- Milestone 3: Prescribe `w₀` at index `r` and `0` at every other index.
  let w : Fin m → W := fun k => if k = r then w₀ else 0
  refine ⟨w, ?_⟩
  -- Milestone 4: Assume a linear map `T` matches the prescribed values and apply it.
  rintro ⟨T, hT⟩
  have h_eq : (0 : W) = a r • w₀ := by
    calc
      (0 : W) = T 0 := (map_zero T).symm
      _ = T (∑ k : Fin m, a k • v k) := by rw [← h_sum]
      _ = ∑ k : Fin m, T (a k • v k) := map_sum T _ _
      _ = ∑ k : Fin m, a k • T (v k) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        exact map_smul T (a k) (v k)
      _ = ∑ k : Fin m, a k • w k := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hT k]
      _ = a r • w₀ := by
        have h_single :
            ∀ k ∈ (Finset.univ : Finset (Fin m)), k ≠ r → a k • w k = 0 := by
          intro k _ hkr
          simp [w, hkr]
        rw [Finset.sum_eq_single r h_single (by simp)]
        simp [w]
  -- Milestone 5: Multiplying by `(a r)⁻¹` yields `w₀ = 0`, contradicting `w₀ ≠ 0`.
  have h_zero_prod : a r • w₀ = 0 := h_eq.symm
  have h_w0 : w₀ = 0 := by
    calc
      w₀ = (1 : 𝔽) • w₀ := (one_smul 𝔽 w₀).symm
      _ = ((a r)⁻¹ * a r) • w₀ := by rw [inv_mul_cancel₀ har]
      _ = (a r)⁻¹ • (a r • w₀) := mul_smul _ _ _
      _ = (a r)⁻¹ • (0 : W) := by rw [h_zero_prod]
      _ = 0 := smul_zero _
  exact hw₀ h_w0

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `obstruction_to_arbitrary_prescription` are jointly
satisfiable over `ℝ` with `V = ℝ`, `W = ℝ`, `m = 2`, and the linearly dependent list
`v = ![1, 1]`.
-/
lemma obstruction_to_arbitrary_prescription_witness :
    ∃ (m : ℕ) (v : Fin m → ℝ),
      0 < m ∧
      (∃ w : ℝ, w ≠ 0) ∧
      ¬ LinearIndependent ℝ v := by
  refine ⟨2, fun _ => (1 : ℝ), by norm_num, ⟨1, one_ne_zero⟩, ?_⟩
  intro h_indep
  rw [Fintype.linearIndependent_iff] at h_indep
  have h_sum : ∑ k : Fin 2, (if k = 0 then (1 : ℝ) else -1) • (1 : ℝ) = 0 := by
    simp [Fin.sum_univ_two]
  have h_zero := h_indep (fun k : Fin 2 => if k = 0 then (1 : ℝ) else -1) h_sum 0
  norm_num at h_zero

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.obstruction_to_arbitrary_prescription' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_to_arbitrary_prescription

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.obstruction_to_arbitrary_prescription_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_to_arbitrary_prescription_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
