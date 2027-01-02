-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms
# Target: Proposition: Permutation Equivariance of Alternating Multilinear Forms
# Markdown Proof: [[Proof of Permutation Equivariance of Alternating Multilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar ring `F` generalizes `ℝ` and `ℂ` (both are commutative rings/fields).
  Finite-dimensionality and nonzeroness of `V`, as well as `m ≥ 1`, are not needed for
  the algebraic identity `α (v ∘ σ) = Equiv.Perm.sign σ • α v`.
  Additional Lean-only technical typeclasses: `[CommRing F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 5: Primary Target Theorem
/--
For any alternating `m`-linear form `α : V [⋀^Fin m]→ₗ[F] F`, any tuple of vectors
`v : Fin m → V`, and any permutation `σ : Equiv.Perm (Fin m)`, permuting the inputs
multiplies the value of `α` by the sign of `σ`:
`α (v ∘ σ) = Equiv.Perm.sign σ • α v`.
-/
theorem permutation_equivariance_of_alternating_forms
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : V [⋀^Fin m]→ₗ[F] F)
    (v : Fin m → V)
    (σ : Equiv.Perm (Fin m)) :
    α (v ∘ σ) = Equiv.Perm.sign σ • α v :=
  α.map_perm v σ

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `permutation_equivariance_of_alternating_forms` are jointly
satisfiable by a nontrivial alternating 2-linear form on `Fin 2 → ℝ` (the determinant):
with `v = ![Pi.single 0 1, Pi.single 1 1]` and `σ = Equiv.swap 0 1`, we have
`Equiv.Perm.sign σ = -1`, `α₀ (v ∘ σ) = -1`, `α₀ v = 1`, and `α₀ (v ∘ σ) ≠ 0`.
-/
lemma permutation_equivariance_of_alternating_forms_witness :
    ∃ (α : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ)
      (v : Fin 2 → (Fin 2 → ℝ))
      (σ : Equiv.Perm (Fin 2)),
      Equiv.Perm.sign σ = -1 ∧
      α (v ∘ σ) = Equiv.Perm.sign σ • α v ∧
      α (v ∘ σ) = -1 ∧
      α (v ∘ σ) ≠ 0 := by
  let α₀ : (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  let v₀ : Fin 2 → (Fin 2 → ℝ) := fun i => Pi.single i 1
  let σ₀ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h_sign : Equiv.Perm.sign σ₀ = -1 := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have h_val : α₀ v₀ = 1 := by
    change Matrix.det (Matrix.of v₀) = 1
    simp [v₀, Matrix.det_fin_two]
  have h_perm : α₀ (v₀ ∘ σ₀) = -1 := by
    rw [permutation_equivariance_of_alternating_forms α₀ v₀ σ₀, h_sign, h_val]
    simp
  refine ⟨α₀, v₀, σ₀, h_sign, permutation_equivariance_of_alternating_forms α₀ v₀ σ₀, h_perm, ?_⟩
  rw [h_perm]
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.permutation_equivariance_of_alternating_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms permutation_equivariance_of_alternating_forms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.permutation_equivariance_of_alternating_forms_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms permutation_equivariance_of_alternating_forms_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
