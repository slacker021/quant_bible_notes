module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4 - Invertibility and Isomorphisms
# Target: Theorem: Equality of Range Dimension and Matrix Rank
# Markdown Proof: [[Proof of Equality of Range Dimension and Matrix Rank]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3D (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[Field 𝔽]`, covering both `ℝ` and `ℂ`.
  The bases `v : Module.Basis (Fin n) 𝔽 V` and `w : Module.Basis (Fin m) 𝔽 W` encode
  the finite-dimensionality and fixed basis assumptions uniformly across all `n, m : ℕ`
  (including boundary cases `n = 0` and `m = 0`).
  In Mathlib, `Matrix.rank A` is defined as `Module.finrank 𝔽 (LinearMap.range A.mulVecLin)`.
  Additional Lean-only technical typeclasses: None beyond `[AddCommGroup]` and `[Module 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

public section

namespace QuantBible.LinearAnalysis1.Module3.Chapter4

-- Shared ambient scalar field and vector spaces
variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any linear map `T : V →ₗ[𝔽] W` between finite-dimensional vector spaces
with fixed bases `v : Module.Basis (Fin n) 𝔽 V` and `w : Module.Basis (Fin m) 𝔽 W`, the
dimension of `LinearMap.range T` equals the rank of its matrix representation
`LinearMap.toMatrix v w T`. Boundary cases `n = 0` and `m = 0` are handled uniformly by
`Fin 0`.
-/
theorem equality_of_range_dim_and_matrix_rank
    (n m : ℕ)
    (v : Module.Basis (Fin n) 𝔽 V)
    (w : Module.Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.range T) = (LinearMap.toMatrix v w T).rank := by
  let A : Matrix (Fin m) (Fin n) 𝔽 := LinearMap.toMatrix v w T
  -- Milestone 1: Express `T` in terms of `A.mulVecLin` and the coordinate isomorphisms.
  have h_factor :
      T = w.equivFun.symm.toLinearMap.comp (A.mulVecLin.comp v.equivFun.toLinearMap) := by
    ext x
    have h_toLin : Matrix.toLin v w A x = T x := by
      simp [A]
    exact h_toLin.symm
  -- Milestone 2: Relate `range T` to `range A.mulVecLin` via `w.equivFun`.
  have h_range :
      LinearMap.range T =
        (LinearMap.range A.mulVecLin).map w.equivFun.symm.toLinearMap := by
    rw [h_factor, LinearMap.range_comp, LinearMap.range_comp]
    have h_surj : LinearMap.range v.equivFun.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr v.equivFun.surjective
    rw [h_surj, Submodule.map_top]
  -- Milestone 3: Conclude equality of dimensions using invariance under linear equivalence.
  have h_finrank_map :
      Module.finrank 𝔽 ((LinearMap.range A.mulVecLin).map w.equivFun.symm.toLinearMap) =
        Module.finrank 𝔽 (LinearMap.range A.mulVecLin) :=
    LinearEquiv.finrank_map_eq w.equivFun.symm (LinearMap.range A.mulVecLin)
  calc
    Module.finrank 𝔽 (LinearMap.range T)
        = Module.finrank 𝔽 ((LinearMap.range A.mulVecLin).map w.equivFun.symm.toLinearMap) := by
          rw [h_range]
    _ = Module.finrank 𝔽 (LinearMap.range A.mulVecLin) := h_finrank_map
    _ = A.rank := by
        rw [Matrix.rank, Matrix.cRank, Module.finrank, Matrix.range_mulVecLin]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `equality_of_range_dim_and_matrix_rank` are jointly
satisfiable by the explicit non-degenerate witness `T(x₁, x₂, x₃) = (x₁, x₂)` from `ℝ³`
to `ℝ²` with standard bases, where `T ≠ 0`, `finrank ℝ (range T) = 2`, and
`rank (M(T)) = 2`.
-/
lemma equality_of_range_dim_and_matrix_rank_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      let v : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
      let w : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
      T ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range T) = 2 ∧
      (LinearMap.toMatrix v w T).rank = 2 := by
  let v : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let w : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | 0 => x 0
        | 1 => x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  have h_ne : T ≠ 0 := by
    intro hT
    have h0 := congrFun (LinearMap.congr_fun hT (v 0)) 0
    simp [T, v, Pi.basisFun_apply] at h0
  have h_surj : Function.Surjective T := by
    intro y
    refine ⟨fun i => match i with | 0 => y 0 | 1 => y 1 | 2 => 0, ?_⟩
    ext i
    fin_cases i <;> rfl
  have h_range_dim : Module.finrank ℝ (LinearMap.range T) = 2 := by
    rw [LinearMap.range_eq_top.mpr h_surj, finrank_top, Module.finrank_fin_fun]
  have h_rank : (LinearMap.toMatrix v w T).rank = 2 := by
    rw [← equality_of_range_dim_and_matrix_rank 3 2 v w T, h_range_dim]
  exact ⟨T, h_ne, h_range_dim, h_rank⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.equality_of_range_dim_and_matrix_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_range_dim_and_matrix_rank

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.equality_of_range_dim_and_matrix_rank_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_range_dim_and_matrix_rank_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4
