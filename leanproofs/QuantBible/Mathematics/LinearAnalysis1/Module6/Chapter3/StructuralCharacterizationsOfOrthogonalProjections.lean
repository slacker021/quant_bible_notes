-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 3 - Orthogonal Complements and Minimization Problems
# Target: Proposition: Structural Characterizations of Orthogonal Projections
# Markdown Proof: [[Proof of Structural Characterizations of Orthogonal Projections]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 6.55-6.58
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]` encode the scalar field
  `𝔽 ∈ {ℝ, ℂ}` and the finite-dimensional inner product space `V` over `𝔽`.
  The orthogonal projection `P_U` onto a subspace `U` is represented canonically as
  `U.starProjection.toLinearMap : V →ₗ[𝕜] V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives orthogonality `⟪u, w⟫ = 0` from the norm-minimization inequality
`‖u‖ ≤ ‖u + λ • w‖` holding for every scalar `λ ∈ 𝕜`.
-/
private lemma inner_eq_zero_of_norm_le_norm_add_smul
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u w : V)
    (h_min : ∀ c : 𝕜, ‖u‖ ≤ ‖u + c • w‖) :
    inner 𝕜 u w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  · have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
    let c' : 𝕜 := -(starRingEnd 𝕜 (inner 𝕜 u w)) / ((‖w‖ : 𝕜) ^ 2)
    have h_le' : ‖u‖ ^ 2 ≤ ‖u + c' • w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg u) (h_min c') 2
    have h_expand' :
        ‖u + c' • w‖ ^ 2 =
          ‖u‖ ^ 2 + 2 * RCLike.re (inner 𝕜 u (c' • w)) + ‖c' • w‖ ^ 2 :=
      norm_add_sq (𝕜 := 𝕜) u (c' • w)
    have h_inner_term :
        inner 𝕜 u (c' • w) = -((‖inner 𝕜 u w‖ : 𝕜) ^ 2) / ((‖w‖ : 𝕜) ^ 2) := by
      rw [inner_smul_right]
      dsimp only [c']
      have h_conj : inner 𝕜 u w * starRingEnd 𝕜 (inner 𝕜 u w) = (‖inner 𝕜 u w‖ : 𝕜) ^ 2 :=
        RCLike.mul_conj (inner 𝕜 u w)
      calc
        (-(starRingEnd 𝕜 (inner 𝕜 u w)) / ((‖w‖ : 𝕜) ^ 2)) * inner 𝕜 u w
            = -(inner 𝕜 u w * starRingEnd 𝕜 (inner 𝕜 u w)) / ((‖w‖ : 𝕜) ^ 2) := by ring
        _ = -((‖inner 𝕜 u w‖ : 𝕜) ^ 2) / ((‖w‖ : 𝕜) ^ 2) := by rw [h_conj]
    have h_re_term :
        RCLike.re (inner 𝕜 u (c' • w)) = -(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2 := by
      rw [h_inner_term]
      have h_cast :
          -((‖inner 𝕜 u w‖ : 𝕜) ^ 2) / ((‖w‖ : 𝕜) ^ 2) =
            ((-(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2 : ℝ) : 𝕜) := by
        push_cast
        rfl
      rw [h_cast, RCLike.ofReal_re]
    have h_norm_term : ‖c' • w‖ ^ 2 = ‖inner 𝕜 u w‖ ^ 2 / ‖w‖ ^ 2 := by
      rw [norm_smul, mul_pow]
      have hc'_norm : ‖c'‖ = ‖inner 𝕜 u w‖ / ‖w‖ ^ 2 := by
        dsimp only [c']
        rw [norm_div, norm_neg, RCLike.norm_conj, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg w)]
      rw [hc'_norm]
      field_simp
    have h_nonneg : 0 ≤ -(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2 := by
      rw [h_expand', h_re_term, h_norm_term] at h_le'
      have h_combine :
          2 * (-(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2) + ‖inner 𝕜 u w‖ ^ 2 / ‖w‖ ^ 2 =
            -(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2 := by
        ring
      linarith
    have h_sq_le : ‖inner 𝕜 u w‖ ^ 2 ≤ 0 := by
      have h_mul := mul_le_mul_of_nonneg_right h_nonneg (le_of_lt hw_sq_pos)
      have h_simp : (-(‖inner 𝕜 u w‖ ^ 2) / ‖w‖ ^ 2) * ‖w‖ ^ 2 = -(‖inner 𝕜 u w‖ ^ 2) := by
        field_simp
      rw [zero_mul, h_simp] at h_mul
      linarith
    have h_sq_eq : ‖inner 𝕜 u w‖ ^ 2 = 0 :=
      le_antisymm h_sq_le (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq_eq)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the equivalence of three structural characterizations of orthogonal
projections on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`:
1. `P = P_U` for some subspace `U ≤ V`.
2. `P² = P` and every vector in `ker P` is orthogonal to every vector in `range P`.
3. `P² = P` and `‖P v‖ ≤ ‖v‖` for every `v ∈ V`.
-/
theorem structural_characterizations_of_orthogonal_projections
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (P : V →ₗ[𝕜] V) :
    ((∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap) ↔
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0)) ∧
    ((P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) ↔
      (P.comp P = P ∧ ∀ v : V, ‖P v‖ ≤ ‖v‖)) := by
  -- Milestone 1: (1) implies (2) and (3).
  have h12 :
      (∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap) →
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) := by
    rintro ⟨U, rfl⟩
    refine ⟨?_, ?_⟩
    · ext v
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)
    · intro u hu w hw
      rcases hu with ⟨x, rfl⟩
      have h_mem_U : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
      have h_ker : U.starProjection w = 0 := hw
      have h_mem_Uperp : w ∈ Uᗮ := by
        rw [← Submodule.ker_starProjection U]
        exact h_ker
      have h_uw : inner 𝕜 (U.starProjection x) w = 0 := h_mem_Uperp _ h_mem_U
      rw [← inner_conj_symm]
      change (starRingEnd 𝕜) (inner 𝕜 (U.starProjection x) w) = 0
      rw [h_uw, map_zero]
  have h13 :
      (∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap) →
      (P.comp P = P ∧ ∀ v : V, ‖P v‖ ≤ ‖v‖) := by
    rintro ⟨U, rfl⟩
    refine ⟨?_, ?_⟩
    · ext v
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)
    · intro v
      exact Submodule.norm_starProjection_apply_le U v
  -- Milestone 2: (2) implies (1).
  have h21 :
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) →
      ∃ U : Submodule 𝕜 V, P = U.starProjection.toLinearMap := by
    rintro ⟨h_idem, h_orth⟩
    let U : Submodule 𝕜 V := LinearMap.range P
    refine ⟨U, ?_⟩
    have h_ker_le : LinearMap.ker P ≤ Uᗮ := by
      intro w hw u hu
      have h_wu : inner 𝕜 w u = 0 := h_orth u hu w hw
      rw [← inner_conj_symm, h_wu, map_zero]
    have h_dim_sum : Module.finrank 𝕜 U + Module.finrank 𝕜 (LinearMap.ker P) = Module.finrank 𝕜 V :=
      LinearMap.finrank_range_add_finrank_ker P
    have h_dim_orth : Module.finrank 𝕜 U + Module.finrank 𝕜 Uᗮ = Module.finrank 𝕜 V :=
      Submodule.finrank_add_finrank_orthogonal U
    have h_dim_eq : Module.finrank 𝕜 (LinearMap.ker P) = Module.finrank 𝕜 Uᗮ := by
      omega
    have h_ker_eq : LinearMap.ker P = Uᗮ :=
      Submodule.eq_of_le_of_finrank_eq h_ker_le h_dim_eq
    ext v
    have h_decomp : ∃ u ∈ U, ∃ w ∈ Uᗮ, u + w = v :=
      ⟨U.starProjection v, Submodule.starProjection_apply_mem U v,
       v - U.starProjection v, Submodule.sub_starProjection_mem_orthogonal v,
       add_sub_cancel _ _⟩
    rcases h_decomp with ⟨u, hu, w, hw, rfl⟩
    have hw_ker : w ∈ LinearMap.ker P := by rw [h_ker_eq]; exact hw
    have hPu : P u = u := by
      rcases hu with ⟨x, rfl⟩
      have h_eq := congrArg (fun f : V →ₗ[𝕜] V => f x) h_idem
      exact h_eq
    have hPw : P w = 0 := hw_ker
    have hP_proj_u : U.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
    have hP_proj_w : U.starProjection w = 0 := (Submodule.starProjection_apply_eq_zero_iff U).mpr hw
    calc
      P (u + w) = P u + P w := map_add P u w
      _ = u + 0 := by rw [hPu, hPw]
      _ = u := add_zero u
      _ = u + 0 := (add_zero u).symm
      _ = U.starProjection u + U.starProjection w := by rw [hP_proj_u, hP_proj_w]
      _ = U.starProjection (u + w) := (map_add U.starProjection u w).symm
  -- Milestone 3: (3) implies (2).
  have h32 :
      (P.comp P = P ∧ ∀ v : V, ‖P v‖ ≤ ‖v‖) →
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner 𝕜 w u = 0) := by
    rintro ⟨h_idem, h_contr⟩
    refine ⟨h_idem, ?_⟩
    intro u hu w hw
    have hPu : P u = u := by
      rcases hu with ⟨x, rfl⟩
      exact congrArg (fun f : V →ₗ[𝕜] V => f x) h_idem
    have hPw : P w = 0 := hw
    have h_min : ∀ c : 𝕜, ‖u‖ ≤ ‖u + c • w‖ := by
      intro c
      have h_eval : P (u + c • w) = u := by
        calc
          P (u + c • w) = P u + c • P w := by rw [map_add, map_smul]
          _ = u + c • 0 := by rw [hPu, hPw]
          _ = u := by simp
      calc
        ‖u‖ = ‖P (u + c • w)‖ := by rw [h_eval]
        _ ≤ ‖u + c • w‖ := h_contr (u + c • w)
    have h_uw : inner 𝕜 u w = 0 :=
      inner_eq_zero_of_norm_le_norm_add_smul u w h_min
    rw [← inner_conj_symm, h_uw, map_zero]
  exact ⟨⟨h12, h21⟩, ⟨fun h2 => h13 (h21 h2), h32⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all three equivalent conditions of
`structural_characterizations_of_orthogonal_projections` are jointly satisfied
by the non-trivial coordinate projection `P(x₀, x₁) = (x₀, 0)` on `ℝ²`.
-/
lemma structural_characterizations_of_orthogonal_projections_witness :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      P ≠ 0 ∧
      P ≠ LinearMap.id ∧
      (∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), P = U.starProjection.toLinearMap) ∧
      (P.comp P = P ∧ ∀ u ∈ LinearMap.range P, ∀ w ∈ LinearMap.ker P, inner ℝ w u = 0) ∧
      (P.comp P = P ∧ ∀ v : EuclideanSpace ℝ (Fin 2), ‖P v‖ ≤ ‖v‖) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {b 0}
  let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := U.starProjection.toLinearMap
  have h1 : ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), P = W.starProjection.toLinearMap :=
    ⟨U, rfl⟩
  have h_equiv := structural_characterizations_of_orthogonal_projections P
  have h2 := h_equiv.1.mp h1
  have h3 := h_equiv.2.mp h2
  have hP_ne_zero : P ≠ 0 := by
    intro h_zero
    have h_b0 : b 0 ∈ U := Submodule.subset_span (Set.mem_singleton (b 0))
    have h_fix : P (b 0) = b 0 := Submodule.starProjection_eq_self_iff.mpr h_b0
    have h_eq : b 0 = 0 := by
      rw [← h_fix, h_zero]
      rfl
    have h_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
    rw [h_eq, norm_zero] at h_norm
    norm_num at h_norm
  have hP_ne_id : P ≠ LinearMap.id := by
    intro h_id
    have h_b1_orth : b 1 ∈ Uᗮ := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx
        rw [inner_smul_left, hx, mul_zero]
    have h_kill : P (b 1) = 0 := (Submodule.starProjection_apply_eq_zero_iff U).mpr h_b1_orth
    have h_eq : b 1 = 0 := by
      calc
        b 1 = LinearMap.id (b 1) := rfl
        _ = P (b 1) := by rw [← h_id]
        _ = 0 := h_kill
    have h_norm : ‖b 1‖ = 1 := b.orthonormal.1 1
    rw [h_eq, norm_zero] at h_norm
    norm_num at h_norm
  exact ⟨P, hP_ne_zero, hP_ne_id, h1, h2, h3⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.structural_characterizations_of_orthogonal_projections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_characterizations_of_orthogonal_projections

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.structural_characterizations_of_orthogonal_projections_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms structural_characterizations_of_orthogonal_projections_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3
