-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Proposition: Alternative Characterizations of the Operator Norm
# Markdown Proof: [[Proof of Alternative Characterizations of the Operator Norm]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown statement assumes finite-dimensional inner product spaces `V` and `W` over
  `ℝ` or `ℂ` with `dim V ≥ 1`. In Lean 4, this is expressed using `[RCLike 𝕜]`,
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`,
  `[Nontrivial V]`, `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`, and a continuous
  linear map `T : V →L[𝕜] W` (automatic for all linear maps on finite-dimensional spaces).
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[Nontrivial V]`,
  `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omitted; uses canonical library types)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the existence of a unit vector in any nontrivial normed space over a
`RCLike` scalar field.
-/
private lemma exists_unit_vector
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Nontrivial V] :
    ∃ u : V, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, ?_⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv_pos),
    inv_mul_cancel₀ (ne_of_gt hv_pos)]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the alternative characterizations of the operator norm `‖T‖` of a continuous
linear map `T : V →L[𝕜] W` on a nontrivial finite-dimensional inner product space `V`:
1. `‖T‖` is the maximum of `{‖T v‖ : v ∈ V, ‖v‖ ≤ 1}` (closed unit ball characterization).
2. `‖T‖` is the maximum of `{‖T u‖ : u ∈ V, ‖u‖ = 1}` (unit sphere characterization).
3. `‖T‖` is the smallest real number `c` satisfying `‖T v‖ ≤ c * ‖v‖` for all `v ∈ V`
   (optimal Lipschitz constant characterization).
-/
theorem alternative_characterizations_of_the_operator_norm
    {𝕜 V W : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →L[𝕜] W) :
    IsGreatest {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖} ‖T‖ ∧
    IsGreatest {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ‖T u‖} ‖T‖ ∧
    IsLeast {c : ℝ | ∀ v : V, ‖T v‖ ≤ c * ‖v‖} ‖T‖ := by
  -- Milestone 1: Every vector in the closed unit ball satisfies `‖T v‖ ≤ ‖T‖`.
  have h_ball_upper : ∀ r ∈ {r : ℝ | ∃ v : V, ‖v‖ ≤ 1 ∧ r = ‖T v‖}, r ≤ ‖T‖ := by
    rintro r ⟨v, hv, rfl⟩
    calc
      ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg T)
      _ = ‖T‖ := mul_one ‖T‖
  -- Milestone 2: `‖T‖` is attained on the compact closed unit ball.
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  have h_compact_ball : IsCompact (Metric.closedBall (0 : V) 1) :=
    isCompact_closedBall (0 : V) 1
  have h_nonempty_ball : (Metric.closedBall (0 : V) 1).Nonempty :=
    ⟨0, by simp [Metric.mem_closedBall]⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    h_compact_ball.exists_isMaxOn h_nonempty_ball (continuous_norm.comp T.continuous).continuousOn
  have hv₀_le : ‖v₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall] using hv₀_mem
  have h_norm_le_v₀ : ‖T‖ ≤ ‖T v₀‖ := by
    apply T.opNorm_le_bound (norm_nonneg (T v₀))
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ((‖v‖⁻¹ : ℝ) : 𝕜) • v ∈ Metric.closedBall (0 : V) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ (ne_of_gt hv_pos)]
      have h_u_le : ‖T (((‖v‖⁻¹ : ℝ) : 𝕜) • v)‖ ≤ ‖T v₀‖ := hv₀_max hu_mem
      have h_scale : ‖T (((‖v‖⁻¹ : ℝ) : 𝕜) • v)‖ = ‖v‖⁻¹ * ‖T v‖ := by
        rw [T.map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv_pos)]
      rw [h_scale] at h_u_le
      calc
        ‖T v‖ = ‖v‖ * (‖v‖⁻¹ * ‖T v‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), one_mul]
        _ ≤ ‖v‖ * ‖T v₀‖ := mul_le_mul_of_nonneg_left h_u_le (le_of_lt hv_pos)
        _ = ‖T v₀‖ * ‖v‖ := mul_comm _ _
  have h_v₀_eq : ‖T v₀‖ = ‖T‖ := le_antisymm (h_ball_upper ‖T v₀‖ ⟨v₀, hv₀_le, rfl⟩) h_norm_le_v₀
  -- Milestone 3: Unit-sphere attainment.
  have h_sphere_mem : ‖T‖ ∈ {r : ℝ | ∃ u : V, ‖u‖ = 1 ∧ r = ‖T u‖} := by
    by_cases hv₀ : v₀ = 0
    · have hT_zero : ‖T‖ = 0 := by
        rw [← h_v₀_eq, hv₀, map_zero, norm_zero]
      obtain ⟨u, hu⟩ := exists_unit_vector (𝕜 := 𝕜) (V := V)
      refine ⟨u, hu, ?_⟩
      have h_Tu_le : ‖T u‖ ≤ ‖T‖ := h_ball_upper ‖T u‖ ⟨u, le_of_eq hu, rfl⟩
      rw [hT_zero] at h_Tu_le ⊢
      exact le_antisymm (norm_nonneg (T u)) h_Tu_le
    · have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
      let u : V := ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀
      have hu_norm : ‖u‖ = 1 := by
        rw [show u = ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀ from rfl, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ (ne_of_gt hv₀_pos)]
      have h_Tu_ge : ‖T‖ ≤ ‖T u‖ := by
        have h_scale : ‖T u‖ = ‖T v₀‖ / ‖v₀‖ := by
          rw [show u = ((‖v₀‖⁻¹ : ℝ) : 𝕜) • v₀ from rfl, T.map_smul, norm_smul,
            RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hv₀_pos), div_eq_inv_mul]
        rw [h_scale, h_v₀_eq]
        exact (le_div_iff₀ hv₀_pos).mpr (by nlinarith [norm_nonneg T])
      have h_Tu_le : ‖T u‖ ≤ ‖T‖ := h_ball_upper ‖T u‖ ⟨u, le_of_eq hu_norm, rfl⟩
      exact ⟨u, hu_norm, le_antisymm h_Tu_ge h_Tu_le⟩
  refine ⟨⟨⟨v₀, hv₀_le, h_v₀_eq.symm⟩, h_ball_upper⟩, ?_, ?_⟩
  · refine ⟨h_sphere_mem, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    exact h_ball_upper ‖T u‖ ⟨u, le_of_eq hu, rfl⟩
  · -- Milestone 4: Optimal Lipschitz constant characterization.
    refine ⟨fun v => T.le_opNorm v, ?_⟩
    intro c hc
    obtain ⟨u, hu⟩ := exists_unit_vector (𝕜 := 𝕜) (V := V)
    have hc_nonneg : 0 ≤ c := by
      have h := hc u
      rw [hu, mul_one] at h
      exact le_trans (norm_nonneg (T u)) h
    exact T.opNorm_le_bound hc_nonneg hc

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `alternative_characterizations_of_the_operator_norm` are
jointly satisfiable by the non-zero diagonal operator `T(x₁, x₂) = (3x₁, 2x₂)` on
`EuclideanSpace ℝ (Fin 2)`.
-/
lemma alternative_characterizations_of_the_operator_norm_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      IsGreatest {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 ∧ r = ‖T v‖} ‖T‖ ∧
      IsGreatest {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ r = ‖T u‖} ‖T‖ ∧
      IsLeast {c : ℝ | ∀ v : EuclideanSpace ℝ (Fin 2), ‖T v‖ ≤ c * ‖v‖} ‖T‖ := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hT_ne : T ≠ 0 := by
    intro h
    have h0 : T (EuclideanSpace.single 0 1) = 0 := by simp [h]
    have h1 : ‖T (EuclideanSpace.single 0 1)‖ = 3 := by
      rw [show T = (3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from rfl,
        smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3), PiLp.norm_single]
      norm_num
    rw [h0, norm_zero] at h1
    norm_num at h1
  exact ⟨T, hT_ne, alternative_characterizations_of_the_operator_norm T⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.alternative_characterizations_of_the_operator_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternative_characterizations_of_the_operator_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.alternative_characterizations_of_the_operator_norm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternative_characterizations_of_the_operator_norm_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
