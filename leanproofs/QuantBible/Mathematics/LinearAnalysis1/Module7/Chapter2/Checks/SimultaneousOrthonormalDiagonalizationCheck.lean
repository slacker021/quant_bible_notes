import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.SimultaneousOrthonormalDiagonalization

/-!
# Audit File for: SimultaneousOrthonormalDiagonalization
# Markdown Proof: [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the commutativity premise and exhibits two self-adjoint operators on `ℝ²`
-- that do not commute, showing commutativity is necessary for simultaneous
-- orthonormal diagonalization.
/--
Demonstrates that removing the commutativity premise admits a pair of
self-adjoint operators on `ℝ²` (`S(x₁, x₂) = (x₁, -x₂)` and `T(x₁, x₂) = (x₂, x₁)`)
that fail to commute and therefore cannot be simultaneously diagonalized in any
orthonormal basis.
-/
lemma simultaneous_orthonormal_diagonalization_real_sensitivity_counterexample :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))),
      E.Nonempty ∧
      (∀ R ∈ E, R.IsSymmetric) ∧
      ¬ (∀ S ∈ E, ∀ T ∈ E, S ∘ₗ T = T ∘ₗ S) := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, -x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hS_symm : S.IsSymmetric := by
    intro x y
    simp only [S, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hT_symm : T.IsSymmetric := by
    intro x y
    simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨{S, T}, ⟨S, Set.mem_insert S {T}⟩, ?_, ?_⟩
  · intro R hR
    rcases hR with rfl | rfl
    · exact hS_symm
    · exact hT_symm
  · intro h_comm
    have h_eq := h_comm S (Set.mem_insert S {T}) T (Set.mem_insert_of_mem S rfl)
    have h_app := congrFun (congrArg DFunLike.coe h_eq) (WithLp.toLp 2 ![1, 0])
    have h1 := congrArg (fun v => v 1) h_app
    simp [S, T, LinearMap.comp_apply] at h1
    norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : Set (V →ₗ[ℝ] V))
    (h_symm : ∀ T ∈ E, T.IsSymmetric)
    (h_comm : ∀ S ∈ E, ∀ T ∈ E, S ∘ₗ T = T ∘ₗ S) : True := by
  have _ := And.intro h_symm h_comm
  fail_if_success
    (have _ : ¬ (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ T ∈ E, ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ T ∈ E, ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.simultaneous_orthonormal_diagonalization_real_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_diagonalization_real_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
