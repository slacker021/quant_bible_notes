-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms and Determinants
# Target: Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists
# Markdown Proof:
  [[Proof of Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`. Finite-dimensionality of `V` and `Nontrivial V`
  are not needed by the proof itself. The alternating `m`-linear form `α` is represented by
  `AlternatingMap F V F (Fin m)`, and linear dependence is `¬ LinearIndependent F v`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `F` be a field, `V` a vector space over `F`, `m` a natural number,
`α : AlternatingMap F V F (Fin m)` an alternating `m`-linear form on `V`,
and `v : Fin m → V` a linearly dependent list in `V`. Then `α v = 0`.
-/
theorem vanishing_on_linearly_dependent_lists
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : AlternatingMap F V F (Fin m))
    (v : Fin m → V)
    (h_dep : ¬ LinearIndependent F v) :
    α v = 0 := by
  -- Extract a nontrivial linear relation `∑ i, c i • v i = 0` with `c k ≠ 0`.
  rw [Fintype.linearIndependent_iff] at h_dep
  push Not at h_dep
  rcases h_dep with ⟨c, h_sum, k, hck⟩
  -- Solve for `v k` as a linear combination of the remaining vectors `v j` (`j ≠ k`).
  have hvk : v k = ∑ j ∈ Finset.univ.erase k, (-(c k)⁻¹ * c j) • v j := by
    have hsplit : c k • v k + ∑ j ∈ Finset.univ.erase k, c j • v j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => c i • v i) (Finset.mem_univ k)]
      exact h_sum
    have hck_vk : c k • v k = - ∑ j ∈ Finset.univ.erase k, c j • v j :=
      eq_neg_of_add_eq_zero_left hsplit
    have h := congr_arg (fun w : V => (c k)⁻¹ • w) hck_vk
    simp only [smul_smul, inv_mul_cancel₀ hck, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib] at h
    rw [h]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← neg_smul]
    congr 1
    ring
  -- Substitute `v k` using multilinearity in slot `k` and the alternating property.
  calc
    α v = α (Function.update v k (v k)) := by rw [Function.update_eq_self]
    _ = α (Function.update v k (∑ j ∈ Finset.univ.erase k, (-(c k)⁻¹ * c j) • v j)) := by
      rw [hvk]
    _ = ∑ j ∈ Finset.univ.erase k,
          (-(c k)⁻¹ * c j) • α (Function.update v k (v j)) := by
      rw [α.map_update_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [α.map_update_smul]
    _ = ∑ j ∈ Finset.univ.erase k, (-(c k)⁻¹ * c j) • (0 : F) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      congr 1
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      exact α.map_eq_zero_of_eq (Function.update v k (v j))
        (by simp [Function.update_of_ne hjk]) hjk
    _ = 0 := by simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `vanishing_on_linearly_dependent_lists` are jointly
satisfiable by a nontrivial alternating `2`-linear form on `ℝ × ℝ`:
`α₀(v) = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1`, with `α₀ ![(1, 0), (0, 1)] = 1 ≠ 0`
and linearly dependent list `v₀ = ![(1, 2), (2, 4)]` satisfying `α₀ v₀ = 0`.
-/
lemma vanishing_on_linearly_dependent_lists_witness :
    ∃ (α : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2)) (v : Fin 2 → ℝ × ℝ),
      α ![(1, 0), (0, 1)] ≠ 0 ∧ ¬ LinearIndependent ℝ v ∧ α v = 0 := by
  let α : AlternatingMap ℝ (ℝ × ℝ) ℝ (Fin 2) :=
    { toFun := fun w => (w 0).1 * (w 1).2 - (w 0).2 * (w 1).1
      map_update_add' := by
        intro _ w i x y
        fin_cases i <;> simp <;> ring
      map_update_smul' := by
        intro _ w i r x
        fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' := by
        intro w i j hij hne
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }
  let v : Fin 2 → ℝ × ℝ := ![(1, 2), (2, 4)]
  refine ⟨α, v, ?_, ?_, ?_⟩
  · change (1 : ℝ) * 1 - 0 * 0 ≠ 0
    norm_num
  · intro h_li
    have h_zero : (2 : ℝ) • v 0 + (-1 : ℝ) • v 1 = 0 := by
      ext <;> simp [v]; norm_num
    have h_eval := (Fintype.linearIndependent_iff.mp h_li) ![2, -1] (by
      simpa [Fin.sum_univ_two] using h_zero)
    have h0 := h_eval 0
    norm_num at h0
  · exact vanishing_on_linearly_dependent_lists α v (by
      intro h_li
      have h_zero : (2 : ℝ) • v 0 + (-1 : ℝ) • v 1 = 0 := by
        ext <;> simp [v]; norm_num
      have h_eval := (Fintype.linearIndependent_iff.mp h_li) ![2, -1] (by
        simpa [Fin.sum_univ_two] using h_zero)
      have h0 := h_eval 0
      norm_num at h0)

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 7: Axiom Audit
section AxiomAudit
open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.vanishing_on_linearly_dependent_lists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanishing_on_linearly_dependent_lists
end AxiomAudit
