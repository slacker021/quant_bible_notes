import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullityAndRankInequalities

/-!
# Audit File for:
  QuantBible.LinearAnalysis1.Module3.Chapter2.NullityAndRankInequalities
# Markdown Proof: [[Proof of Nullity and Rank Inequalities for Compositions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Without finite-dimensionality on `U`, `Module.finrank` returns `0` on infinite-dimensional
-- spaces, so a map whose composition has a 1-dimensional kernel while `ker S` and `ker T` are
-- trivial (or infinite-dimensional, hence `finrank = 0`) violates the `finrank` inequality.
-- Specifically, let `T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` be the identity and
-- `S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` zero out coordinate `0`: `S f n = if n = 0 then 0 else f n`.
-- Wait: here `ker (S ∘ T) = ker S` (both dim 1), so equality holds.
-- Instead, for `rank_comp_le_min_rank`, take `U = V = W = ℕ → ℝ` with `T = id` and `S` projecting
-- onto `ℝ` (dim 1): then `finrank (range (S ∘ T)) = 1` while `finrank (range T) = finrank (ℕ → ℝ) = 0`,
-- giving `1 ≤ min 1 0 = 0`, a contradiction!
/--
Demonstrates that removing `[FiniteDimensional F U]` invalidates the
`Module.finrank` formulation of `rank_comp_le_min_rank`, because
`Module.finrank ℝ (ℕ → ℝ) = 0` while `S.comp LinearMap.id` has range `ℝ` of
dimension `1`.
-/
lemma rank_comp_sensitivity_counterexample :
    ∃ (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (S : (ℕ → ℝ) →ₗ[ℝ] ℝ),
      ¬ (Module.finrank ℝ (LinearMap.range (S.comp T)) ≤
          min (Module.finrank ℝ (LinearMap.range S))
            (Module.finrank ℝ (LinearMap.range T))) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id
  let S : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, S, ?_⟩
  have h_not_fd : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
    intro h_fd
    let n : ℕ := Module.finrank ℝ (ℕ → ℝ) + 1
    let eval : (ℕ → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun f i => f i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h_surj : Function.Surjective eval := by
      intro g
      refine ⟨fun k => if h : k < n then g ⟨k, h⟩ else 0, ?_⟩
      ext i
      simp [eval, i.isLt]
    have h_le : Module.finrank ℝ (Fin n → ℝ) ≤ Module.finrank ℝ (ℕ → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective h_surj
    rw [Module.finrank_fin_fun ℝ] at h_le
    omega
  have h_range_T : Module.finrank ℝ (LinearMap.range T) = 0 := by
    have h_top : LinearMap.range T = ⊤ := LinearMap.range_id
    rw [h_top, finrank_top]
    exact Module.finrank_of_infinite_dimensional h_not_fd
  have h_range_ST : Module.finrank ℝ (LinearMap.range (S.comp T)) = 1 := by
    have h_top : LinearMap.range (S.comp T) = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨fun _ => r, ?_⟩
      simp [S, T]
    rw [h_top, finrank_top, Module.finrank_self ℝ]
  rw [h_range_T, h_range_ST]
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : U →ₗ[F] V)
    (S : V →ₗ[F] W) : True := by
  have _ := T
  have _ := S
  fail_if_success
    (have _ :
      Module.finrank F (LinearMap.ker (S.comp T)) >
        Module.finrank F (LinearMap.ker S) + Module.finrank F (LinearMap.ker T) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.rank_comp_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_comp_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
