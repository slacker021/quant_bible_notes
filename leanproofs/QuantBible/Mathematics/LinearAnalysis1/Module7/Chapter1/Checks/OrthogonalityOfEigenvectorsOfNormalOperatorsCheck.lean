import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.OrthogonalityOfEigenvectorsOfNormalOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.OrthogonalityOfEigenvectorsOfNormalOperators
# Markdown Proof: [[Proof of Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal
  Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open LinearMap

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the normality premise admits a concrete operator
on `EuclideanSpace ℝ (Fin 2)` with distinct eigenvalues `0` and `1` whose
corresponding eigenvectors `(1, 0)` and `(1, 1)` are not orthogonal.
-/
lemma eigenvectors_orthogonal_of_normal_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (α β : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      α ≠ β ∧
      u ≠ 0 ∧
      v ≠ 0 ∧
      T u = α • u ∧
      T v = β • v ∧
      inner ℝ u v ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun i => if i = 0 then 1 else 0)
  let v : EuclideanSpace ℝ (Fin 2) :=
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun i => if i = 0 then 1 else 1)
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun _ => x 1)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨T, 0, 1, u, v, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [u] at this
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [v] at this
  · ext i
    fin_cases i <;> simp [T, u]
  · ext i
    fin_cases i <;> simp [T, v]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, u, v]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_normal : T ∘ₗ adjoint T = adjoint T ∘ₗ T)
    (α β : 𝕜)
    (h_distinct : α ≠ β)
    (u v : V)
    (hu_ne : u ≠ 0)
    (hv_ne : v ≠ 0)
    (hu_eig : T u = α • u)
    (hv_eig : T v = β • v) : True := by
  have _ := And.intro h_normal (And.intro h_distinct (And.intro hu_ne
    (And.intro hv_ne (And.intro hu_eig hv_eig))))
  fail_if_success
    (have _ : ¬ (inner 𝕜 u v = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (inner 𝕜 u v = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.eigenvectors_orthogonal_of_normal_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvectors_orthogonal_of_normal_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
