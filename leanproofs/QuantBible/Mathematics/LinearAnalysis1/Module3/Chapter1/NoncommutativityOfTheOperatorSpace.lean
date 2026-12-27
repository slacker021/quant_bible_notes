-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 1 - The Vector Space of Linear Maps
# Target: Proposition: Noncommutativity of the Operator Space in Dimension Exceeding One
# Markdown Proof: [[Proof of Noncommutativity of the Operator Space in Dimension Exceeding One]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ex. 3A.14
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, generalized
  from `ℝ` and `ℂ` to an arbitrary scalar field `𝔽` (`[Field 𝔽]`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the space of linear operators on a finite-dimensional vector
space `V` over a field `𝔽` with `dim V > 1` is noncommutative under composition:
there exist linear operators `S, T : V →ₗ[𝔽] V` such that `S ∘ T ≠ T ∘ S`.
-/
theorem noncommutativity_of_the_operator_space
    (𝔽 : Type*) [Field 𝔽]
    (V : Type*) [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (h_dim : 1 < Module.finrank 𝔽 V) :
    ∃ (S T : V →ₗ[𝔽] V), S.comp T ≠ T.comp S := by
  -- Milestone 1: Select a finite basis of length `n = finrank 𝔽 V ≥ 2` and two distinct indices.
  let n : ℕ := Module.finrank 𝔽 V
  let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
  have h_zero_lt : 0 < n := Nat.lt_trans Nat.zero_lt_one h_dim
  let i₀ : Fin n := ⟨0, h_zero_lt⟩
  let i₁ : Fin n := ⟨1, h_dim⟩
  have h_idx_ne : i₀ ≠ i₁ := by
    intro h_eq
    have h_val : (0 : ℕ) = 1 := congrArg Fin.val h_eq
    omega
  -- Milestone 2: The first basis vector is nonzero by linear independence.
  have h_v0_ne_zero : b i₀ ≠ 0 := b.ne_zero i₀
  -- Milestone 3: Construct `S` and `T` via the linear map lemma (`Basis.constr`).
  let S : V →ₗ[𝔽] V := b.constr 𝔽 (fun i => if i = i₁ then b i₀ else 0)
  let T : V →ₗ[𝔽] V := b.constr 𝔽 (fun i => if i = i₀ then b i₁ else 0)
  refine ⟨S, T, ?_⟩
  -- Milestone 4: Evaluate `S ∘ T` and `T ∘ S` on `b i₀`.
  have h_S_v0 : S (b i₀) = 0 := by
    change b.constr 𝔽 (fun i => if i = i₁ then b i₀ else 0) (b i₀) = 0
    rw [Module.Basis.constr_basis]
    simp [h_idx_ne]
  have h_S_v1 : S (b i₁) = b i₀ := by
    change b.constr 𝔽 (fun i => if i = i₁ then b i₀ else 0) (b i₁) = b i₀
    rw [Module.Basis.constr_basis]
    simp
  have h_T_v0 : T (b i₀) = b i₁ := by
    change b.constr 𝔽 (fun i => if i = i₀ then b i₁ else 0) (b i₀) = b i₁
    rw [Module.Basis.constr_basis]
    simp
  have h_ST : (S.comp T) (b i₀) = b i₀ := by
    calc
      (S.comp T) (b i₀) = S (T (b i₀)) := rfl
      _ = S (b i₁) := by rw [h_T_v0]
      _ = b i₀ := h_S_v1
  have h_TS : (T.comp S) (b i₀) = 0 := by
    calc
      (T.comp S) (b i₀) = T (S (b i₀)) := rfl
      _ = T 0 := by rw [h_S_v0]
      _ = 0 := T.map_zero
  -- Milestone 5: Conclude `S.comp T ≠ T.comp S` from disagreement at `b i₀`.
  intro h_comm
  have h_eq_at_v0 : (S.comp T) (b i₀) = (T.comp S) (b i₀) :=
    congrArg (fun f : V →ₗ[𝔽] V => f (b i₀)) h_comm
  rw [h_ST, h_TS] at h_eq_at_v0
  exact h_v0_ne_zero h_eq_at_v0

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `noncommutativity_of_the_operator_space` are
satisfied by `V = ℝ²` over `ℝ`, with explicit noncommuting operators
`S(x₁, x₂) = (x₂, 0)` and `T(x₁, x₂) = (x₁, x₁)` distinguished at `(1, 0)`.
-/
lemma noncommutativity_of_the_operator_space_witness :
    1 < Module.finrank ℝ (Fin 2 → ℝ) ∧
    ∃ (S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      (S.comp T) ![1, 0] ≠ (T.comp S) ![1, 0] := by
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_fin_fun]
    norm_num
  · let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 1, 0]
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp
        map_smul' := fun c x => by
          ext i
          fin_cases i <;> simp }
    let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0, x 0]
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp
        map_smul' := fun c x => by
          ext i
          fin_cases i <;> simp }
    refine ⟨S, T, ?_⟩
    intro h_eq
    have h_coord : (S.comp T) ![1, 0] 0 = (T.comp S) ![1, 0] 0 :=
      congrFun h_eq 0
    norm_num [S, T] at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.noncommutativity_of_the_operator_space' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noncommutativity_of_the_operator_space

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.noncommutativity_of_the_operator_space_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noncommutativity_of_the_operator_space_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
