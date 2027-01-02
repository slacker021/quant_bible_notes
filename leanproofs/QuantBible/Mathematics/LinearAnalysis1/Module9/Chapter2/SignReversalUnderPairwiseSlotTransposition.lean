-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Permutations and Sign Reversal
# Target: Lemma: Sign Reversal Under Pairwise Slot Transposition
# Markdown Proof: [[Proof of Sign Reversal Under Pairwise Slot Transposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` (no characteristic restriction is needed).
  Finite-dimensionality of `V` is not needed for the proof.
  Slot indices are modeled by `Fin m` with distinct `j k : Fin m` (`j ≠ k`);
  the polarization proof works for all `j ≠ k` without requiring `j < k`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For an alternating `m`-linear form `α : AlternatingMap F V F (Fin m)` and any two distinct
slot indices `j k : Fin m` (`j ≠ k`), swapping the entries in slots `j` and `k` reverses the
sign of `α`:
`α (Function.update (Function.update v j (v k)) k (v j)) = -α v`.
-/
theorem sign_reversal_under_pairwise_slot_transposition
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : AlternatingMap F V F (Fin m))
    (v : Fin m → V)
    {j k : Fin m}
    (hjk : j ≠ k) :
    α (Function.update (Function.update v j (v k)) k (v j)) = -α v := by
  -- Milestone 1: Polarize slots `j` and `k` with `v j + v k`.
  let u : Fin m → V := Function.update (Function.update v j (v j + v k)) k (v j + v k)
  have hu_eq : u j = u k := by
    simp only [u, Function.update_of_ne hjk, Function.update_self]
  have h_zero : α u = 0 := α.map_eq_zero_of_eq u hu_eq hjk
  -- Milestone 2: Expand `α u` using linearity in slot `j`, then slot `k`.
  have h_expand_k :
      α u =
        α (Function.update (Function.update v j (v j + v k)) k (v j)) +
        α (Function.update (Function.update v j (v j + v k)) k (v k)) := by
    exact α.map_update_add (Function.update v j (v j + v k)) k (v j) (v k)
  have h_swap_jk :
      ∀ (a b : V),
        Function.update (Function.update v j a) k b =
        Function.update (Function.update v k b) j a := fun a b =>
    Function.update_comm hjk a b v
  have h_expand_j1 :
      α (Function.update (Function.update v j (v j + v k)) k (v j)) =
        α (Function.update (Function.update v j (v j)) k (v j)) +
        α (Function.update (Function.update v j (v k)) k (v j)) := by
    rw [h_swap_jk (v j + v k) (v j), h_swap_jk (v j) (v j), h_swap_jk (v k) (v j)]
    exact α.map_update_add (Function.update v k (v j)) j (v j) (v k)
  have h_expand_j2 :
      α (Function.update (Function.update v j (v j + v k)) k (v k)) =
        α (Function.update (Function.update v j (v j)) k (v k)) +
        α (Function.update (Function.update v j (v k)) k (v k)) := by
    rw [h_swap_jk (v j + v k) (v k), h_swap_jk (v j) (v k), h_swap_jk (v k) (v k)]
    exact α.map_update_add (Function.update v k (v k)) j (v j) (v k)
  -- Milestone 3: Diagonal terms vanish by the alternating property.
  have h_diag_j : α (Function.update (Function.update v j (v j)) k (v j)) = 0 := by
    apply α.map_eq_zero_of_eq _ _ hjk
    simp only [Function.update_of_ne hjk, Function.update_self]
  have h_diag_k : α (Function.update (Function.update v j (v k)) k (v k)) = 0 := by
    apply α.map_eq_zero_of_eq _ _ hjk
    simp only [Function.update_of_ne hjk, Function.update_self]
  have h_orig : Function.update (Function.update v j (v j)) k (v k) = v := by
    simp only [Function.update_eq_self]
  -- Milestone 4: Combine to obtain `α (swapped) + α v = 0` and rearrange.
  have h_sum_zero : α (Function.update (Function.update v j (v k)) k (v j)) + α v = 0 := by
    rw [h_expand_k, h_expand_j1, h_expand_j2, h_diag_j, h_diag_k, h_orig] at h_zero
    simpa only [zero_add, add_zero] using h_zero
  exact eq_neg_of_add_eq_zero_left h_sum_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `sign_reversal_under_pairwise_slot_transposition` are jointly
satisfiable by the `2 × 2` determinant `Matrix.detRowAlternating` on `ℝ²` with `v₁ = (1, 0)`,
`v₂ = (0, 1)`, `j = 0`, `k = 1`: `α(v₁, v₂) = 1` and `α(v₂, v₁) = -1 = -α(v₁, v₂)`.
-/
lemma sign_reversal_under_pairwise_slot_transposition_witness :
    ∃ (α : AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2)) (v : Fin 2 → Fin 2 → ℝ),
      (0 : Fin 2) ≠ 1 ∧
      α v = 1 ∧
      α (Function.update (Function.update v 0 (v 1)) 1 (v 0)) = -1 ∧
      α (Function.update (Function.update v 0 (v 1)) 1 (v 0)) = -α v := by
  let α₀ : AlternatingMap ℝ (Fin 2 → ℝ) ℝ (Fin 2) := Matrix.detRowAlternating
  let v₀ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h_val : α₀ v₀ = 1 := by
    change Matrix.det (Matrix.of v₀) = 1
    rw [Matrix.det_fin_two]
    norm_num [v₀]
  have h_swap : α₀ (Function.update (Function.update v₀ 0 (v₀ 1)) 1 (v₀ 0)) = -α₀ v₀ :=
    sign_reversal_under_pairwise_slot_transposition α₀ v₀ h01
  refine ⟨α₀, v₀, h01, h_val, ?_, h_swap⟩
  rw [h_swap, h_val]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.sign_reversal_under_pairwise_slot_transposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sign_reversal_under_pairwise_slot_transposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.sign_reversal_under_pairwise_slot_transposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sign_reversal_under_pairwise_slot_transposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
