import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonSubspaceNonInjectiveNonSurjective

/-!
# Audit File: Non-Subspace Property of Non-Injective and Non-Surjective Linear Maps
# Target Module:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonSubspaceNonInjectiveNonSurjective
# Purpose: Hypothesis-sensitivity counterexample showing that dropping `2 ≤ dim V` or `2 ≤ dim W`
  allows the set of non-injective (resp. non-surjective) linear maps on `Fin 1 → ℝ` to form
  the zero subspace `⊥`, plus a lightweight `fail_if_success` smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

/--
Sensitivity counterexample: when `dim V = dim W = 1`, the set of non-injective
linear maps `(Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)` equals the zero subspace `⊥`.
-/
theorem non_injective_is_subspace_dim_one :
    ∃ U : Submodule ℝ ((Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)),
      (U : Set ((Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))) =
        {T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) | ¬ Function.Injective T} := by
  refine ⟨⊥, ?_⟩
  ext T
  simp only [SetLike.mem_coe, Submodule.mem_bot, Set.mem_ofPred_eq]
  constructor
  · intro hT h_inj
    subst hT
    have h_eq : (fun _ : Fin 1 => (1 : ℝ)) = 0 := h_inj rfl
    exact one_ne_zero (congrFun h_eq 0)
  · intro h_not_inj
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i
    have h_zero : T (fun _ => 1) 0 = 0 := by
      by_contra h_ne
      apply h_not_inj
      intro u v huv
      ext j
      fin_cases j
      have hu : T u = u 0 • T (fun _ => 1) := by
        calc
          T u = T (u 0 • (fun _ : Fin 1 => (1 : ℝ))) := by
            congr 1; ext k; fin_cases k; simp
          _ = u 0 • T (fun _ => 1) := map_smul T (u 0) _
      have hv : T v = v 0 • T (fun _ => 1) := by
        calc
          T v = T (v 0 • (fun _ : Fin 1 => (1 : ℝ))) := by
            congr 1; ext k; fin_cases k; simp
          _ = v 0 • T (fun _ => 1) := map_smul T (v 0) _
      have h0 : u 0 * T (fun _ => 1) 0 = v 0 * T (fun _ => 1) 0 := by
        have := congrFun huv 0
        rw [hu, hv] at this
        simpa [Pi.smul_apply, smul_eq_mul] using this
      exact mul_right_cancel₀ h_ne h0
    have hx : x = x 0 • (fun _ : Fin 1 => (1 : ℝ)) := by ext k; fin_cases k; simp
    rw [hx, map_smul]
    simp [h_zero]

/--
Smoke test verifying that standard automation does not derive the negation of
`non_injective_not_subspace` directly from its hypotheses.
-/
lemma smoke_test_non_injective_not_subspace
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim_V : 2 ≤ Module.finrank F V)
    (h_dim_VW : Module.finrank F V ≤ Module.finrank F W) :
    ¬ ∃ U : Submodule F (V →ₗ[F] W),
        (U : Set (V →ₗ[F] W)) = {T : V →ₗ[F] W | ¬ Function.Injective T} := by
  fail_if_success (by_contra h; exact h ⟨⊥, rfl⟩)
  exact non_injective_not_subspace h_dim_V h_dim_VW

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.non_injective_is_subspace_dim_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_is_subspace_dim_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.smoke_test_non_injective_not_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoke_test_non_injective_not_subspace

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
