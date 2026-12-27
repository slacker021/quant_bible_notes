-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3
# Target: Theorem: Matrix of a Product of Linear Maps
# Markdown Proof: [[Proof of Matrix of a Product of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.43
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized to any commutative field `𝔽` (which includes `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup U]`, `[Module 𝔽 U]`,
  `[AddCommGroup V]`, `[Module 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

-- Zone 5: Primary Target Theorem
/--
For finite-dimensional vector spaces `U`, `V`, and `W` over a field `𝔽` with fixed bases
`bU`, `bV`, and `bW` indexed by `Fin p`, `Fin n`, and `Fin m` respectively, and linear maps
`T : U →ₗ[𝔽] V` and `S : V →ₗ[𝔽] W`, the matrix of the composition `S.comp T` equals the
matrix product of the matrix of `S` and the matrix of `T`.
-/
theorem matrix_of_product_of_linear_maps
    {𝔽 : Type*} [Field 𝔽]
    {U V W : Type*}
    [AddCommGroup U] [Module 𝔽 U]
    [AddCommGroup V] [Module 𝔽 V]
    [AddCommGroup W] [Module 𝔽 W]
    {m n p : ℕ}
    (bU : Module.Basis (Fin p) 𝔽 U)
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (T : U →ₗ[𝔽] V)
    (S : V →ₗ[𝔽] W) :
    LinearMap.toMatrix bU bW (S.comp T) =
      LinearMap.toMatrix bV bW S * LinearMap.toMatrix bU bV T := by
  set A : Matrix (Fin m) (Fin n) 𝔽 := LinearMap.toMatrix bV bW S
  set B : Matrix (Fin n) (Fin p) 𝔽 := LinearMap.toMatrix bU bV T
  set C : Matrix (Fin m) (Fin p) 𝔽 := LinearMap.toMatrix bU bW (S.comp T)
  ext j k
  -- Milestone 1: Recall the basis expansions of `T (bU k)`, `S (bV r)`, and `(S.comp T) (bU k)`.
  have hT : T (bU k) = ∑ r : Fin n, B r k • bV r := by
    simp [B, LinearMap.toMatrix_apply]
  have hS : ∀ r : Fin n, S (bV r) = ∑ i : Fin m, A i r • bW i := by
    intro r
    simp [A, LinearMap.toMatrix_apply]
  have hST : (S.comp T) (bU k) = ∑ i : Fin m, C i k • bW i := by
    simp [C, LinearMap.toMatrix_apply]
  -- Milestone 2: Expand `(S.comp T) (bU k)` via linearity and swap the finite double sum.
  have h_expand :
      (S.comp T) (bU k) = ∑ i : Fin m, (∑ r : Fin n, A i r * B r k) • bW i := by
    calc
      (S.comp T) (bU k) = S (T (bU k)) := rfl
      _ = S (∑ r : Fin n, B r k • bV r) := by rw [hT]
      _ = ∑ r : Fin n, B r k • S (bV r) := by
        simp [map_sum, map_smul]
      _ = ∑ r : Fin n, B r k • (∑ i : Fin m, A i r • bW i) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [hS r]
      _ = ∑ r : Fin n, ∑ i : Fin m, (A i r * B r k) • bW i := by
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [smul_smul, mul_comm]
      _ = ∑ i : Fin m, ∑ r : Fin n, (A i r * B r k) • bW i := Finset.sum_comm
      _ = ∑ i : Fin m, (∑ r : Fin n, A i r * B r k) • bW i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_smul]
  -- Milestone 3: Apply unique representation in the basis `bW` to compare the `(j, k)`-entries.
  have h_eq :
      ∑ i : Fin m, C i k • bW i =
        ∑ i : Fin m, (∑ r : Fin n, A i r * B r k) • bW i := by
    rw [← hST, h_expand]
  have h_coord : C j k = ∑ r : Fin n, A j r * B r k := by
    have h_repr := congrArg (fun w => bW.repr w j) h_eq
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h_repr
  -- Milestone 4: Match the right-hand side with the definition of matrix multiplication.
  calc
    C j k = ∑ r : Fin n, A j r * B r k := h_coord
    _ = (A * B) j k := by rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `matrix_of_product_of_linear_maps` are jointly satisfiable
by an explicit non-degenerate pair of linear maps on `ℝ²` with the standard basis.
-/
lemma matrix_of_product_of_linear_maps_witness :
    ∃ (T S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let b := Pi.basisFun ℝ (Fin 2)
      T ≠ 0 ∧
      S ≠ 0 ∧
      LinearMap.toMatrix b b (S.comp T) =
        LinearMap.toMatrix b b S * LinearMap.toMatrix b b T := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![2 * y 0, y 0 - y 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp; ring }
  refine ⟨T, S, ?_, ?_, ?_⟩
  · intro hT
    have h0 := congrFun (congrArg (fun f => f ![1, 0]) hT) 0
    simp [T] at h0
  · intro hS
    have h0 := congrFun (congrArg (fun f => f ![1, 0]) hS) 0
    norm_num [S] at h0
  · exact matrix_of_product_of_linear_maps
      (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) T S

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_of_product_of_linear_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_product_of_linear_maps

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.matrix_of_product_of_linear_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_of_product_of_linear_maps_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
