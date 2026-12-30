import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.SimilarityClassificationViaJordanForm

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.SimilarityClassificationViaJordanForm
# Markdown Proof: [[Proof of Complete Similarity Classification of Complex Operators via Jordan Form]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and axiom audit.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

open scoped Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Two non-similar operators on `ℂ²` with the same eigenvalue `2` and the same `k = 1`
-- eigenspace? Actually, `S = 2I` and `T = J₂(2)` have the same eigenvalue `2` and same
-- characteristic polynomial `(z - 2)²`, yet differ in shifted-power nullity at `μ = 2, k = 1`
-- (`2 ≠ 1`), so they are NOT similar.
/--
Demonstrates that having the same spectrum and dimension is insufficient for similarity:
`S = 2I` and `T(z₁, z₂) = (2z₁ + z₂, 2z₂)` on `ℂ²` are not similar because they fail
`EqualShiftedNullities`.
-/
lemma similarity_sensitivity_counterexample :
    ∃ (S T : Module.End ℂ (Fin 2 → ℂ)),
      ¬ EqualShiftedNullities S T ∧
      ¬ OperatorsSimilar S T := by
  let S : Module.End ℂ (Fin 2 → ℂ) := (2 : ℂ) • LinearMap.id
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![2 * v 0 + v 1, 2 * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hnot_null : ¬ EqualShiftedNullities S T := by
    intro h
    have h1 := h 2 1 le_rfl
    have hS_zero : (S - (2 : ℂ) • LinearMap.id) ^ 1 = 0 := by
      simp [S]
    have hS_ker : Module.finrank ℂ (LinearMap.ker ((S - (2 : ℂ) • LinearMap.id) ^ 1)) = 2 := by
      rw [hS_zero, LinearMap.ker_zero, finrank_top]
      simp
    have hT_ne : (T - (2 : ℂ) • LinearMap.id) ^ 1 ≠ 0 := by
      intro hz
      have := congr_fun (congr_arg (fun f : Module.End ℂ (Fin 2 → ℂ) => f ![0, 1]) hz) 0
      norm_num [T] at this
    have hT_lt : Module.finrank ℂ (LinearMap.ker ((T - (2 : ℂ) • LinearMap.id) ^ 1)) < 2 := by
      have h_ne_top : LinearMap.ker ((T - (2 : ℂ) • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ^ 1) ≠ ⊤ := by
        intro htop
        apply hT_ne
        apply LinearMap.ext
        intro v
        have hv : v ∈ LinearMap.ker ((T - (2 : ℂ) • (LinearMap.id : Module.End ℂ (Fin 2 → ℂ))) ^ 1) := by
          rw [htop]; trivial
        exact LinearMap.mem_ker.mp hv
      have h_finrank_top : Module.finrank ℂ (⊤ : Submodule ℂ (Fin 2 → ℂ)) = 2 := by
        rw [finrank_top]; simp
      have h_lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h_ne_top)
      rwa [h_finrank_top] at h_lt
    omega
  have hnot_sim : ¬ OperatorsSimilar S T :=
    fun hsim => hnot_null (operatorsSimilar_imp_equalShiftedNullities S T hsim)
  exact ⟨S, T, hnot_null, hnot_sim⟩

-- Audit 2: Axiom Audit
open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3 in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.operatorsSimilar_imp_equalShiftedNullities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operatorsSimilar_imp_equalShiftedNullities

open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3 in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.reversalMatrix_conj_jordanBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reversalMatrix_conj_jordanBlock

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
