-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 5 (Singular Value Decomposition)
# Target: Theorem: Rank, Injectivity, and Surjectivity via Positive Singular Values
# Markdown Proof: [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, 7.66–7.67
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, and `[FiniteDimensional 𝕜 W]`.
  The spectral decomposition of the Gram operator `T.adjoint ∘ₗ T` is supplied atomically
  as an orthonormal eigenbasis `b` with nonnegative real eigenvalues `μ`, whose nonnegative
  square roots `Real.sqrt (μ i)` are the singular values of `T`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear map between finite-dimensional inner product spaces has the same
kernel as its Gram operator `T.adjoint ∘ₗ T`.
-/
private lemma ker_gram_eq_ker
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    LinearMap.ker (T.adjoint ∘ₗ T) = LinearMap.ker T := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hv
    have h_inner : inner 𝕜 (T v) (T v) = 0 := by
      calc
        inner 𝕜 (T v) (T v) = inner 𝕜 v (T.adjoint (T v)) := by
          symm
          exact LinearMap.adjoint_inner_right T v (T v)
        _ = inner 𝕜 v 0 := by rw [hv]
        _ = 0 := inner_zero_right v
    exact inner_self_eq_zero.mp h_inner
  · intro hv
    rw [hv, map_zero]

/--
Shows that a linear map between finite-dimensional inner product spaces has the same
rank as its Gram operator `T.adjoint ∘ₗ T`.
-/
private lemma finrank_range_gram_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    Module.finrank 𝕜 (LinearMap.range (T.adjoint ∘ₗ T)) =
      Module.finrank 𝕜 (LinearMap.range T) := by
  have h_rn_T := LinearMap.finrank_range_add_finrank_ker T
  have h_rn_G := LinearMap.finrank_range_add_finrank_ker (T.adjoint ∘ₗ T)
  have h_ker : Module.finrank 𝕜 (LinearMap.ker (T.adjoint ∘ₗ T)) =
      Module.finrank 𝕜 (LinearMap.ker T) := by
    rw [ker_gram_eq_ker T]
  omega

/--
Identifies the range of a Gram operator with the span of the eigenvectors corresponding
to strictly positive eigenvalues.
-/
private lemma range_gram_eq_span_pos
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (T : V →ₗ[𝕜] W)
    (b : OrthonormalBasis (Fin n) 𝕜 V)
    (μ : Fin n → ℝ)
    (h_nonneg : ∀ i : Fin n, 0 ≤ μ i)
    (h_eig : ∀ i : Fin n, (T.adjoint ∘ₗ T) (b i) = (μ i : 𝕜) • b i) :
    LinearMap.range (T.adjoint ∘ₗ T) =
      Submodule.span 𝕜 ((fun i : Fin n => b i) '' {i : Fin n | 0 < μ i}) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have h_repr : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
    rw [h_repr, map_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    rw [map_smul, h_eig i, smul_smul]
    by_cases h_pos : 0 < μ i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h_pos, rfl⟩)
    · have h_zero : μ i = 0 := le_antisymm (not_lt.mp h_pos) (h_nonneg i)
      simp [h_zero]
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, h_pos, rfl⟩
    refine ⟨((μ i)⁻¹ : 𝕜) • b i, ?_⟩
    rw [map_smul, h_eig i, smul_smul]
    have h_ne : (μ i : 𝕜) ≠ 0 := by
      exact_mod_cast (ne_of_gt h_pos)
    simp [inv_mul_cancel₀ h_ne]

-- Zone 5: Primary Target Theorem
/--
Characterizes injectivity, rank, and surjectivity of a linear map `T` between
finite-dimensional inner product spaces in terms of the positive singular values
`Real.sqrt (μ i)` obtained from an orthonormal eigenbasis of `T.adjoint ∘ₗ T`.
-/
theorem rank_injectivity_surjectivity_via_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (T : V →ₗ[𝕜] W)
    (b : OrthonormalBasis (Fin n) 𝕜 V)
    (μ : Fin n → ℝ)
    (h_nonneg : ∀ i : Fin n, 0 ≤ μ i)
    (h_eig : ∀ i : Fin n, (T.adjoint ∘ₗ T) (b i) = (μ i : 𝕜) • b i) :
    (Function.Injective T ↔ ∀ i : Fin n, Real.sqrt (μ i) ≠ 0) ∧
    (Module.finrank 𝕜 (LinearMap.range T) =
      (Finset.univ.filter (fun i : Fin n => 0 < Real.sqrt (μ i))).card) ∧
    (Function.Surjective T ↔
      (Finset.univ.filter (fun i : Fin n => 0 < Real.sqrt (μ i))).card =
        Module.finrank 𝕜 W) := by
  classical
  -- Milestone 1: Relate strict positivity of `Real.sqrt (μ i)` to `0 < μ i`.
  have h_sqrt_pos_iff : ∀ i : Fin n, 0 < Real.sqrt (μ i) ↔ 0 < μ i := by
    intro i
    exact Real.sqrt_pos
  have h_sqrt_ne_zero_iff : ∀ i : Fin n, Real.sqrt (μ i) ≠ 0 ↔ 0 < μ i := by
    intro i
    rw [← h_sqrt_pos_iff i]
    constructor
    · intro h_ne
      exact lt_of_le_of_ne (Real.sqrt_nonneg (μ i)) (Ne.symm h_ne)
    · intro h_pos
      exact ne_of_gt h_pos
  -- Milestone 2: Prove part (b), identifying the rank with the count of positive singular values.
  have h_rank :
      Module.finrank 𝕜 (LinearMap.range T) =
        (Finset.univ.filter (fun i : Fin n => 0 < Real.sqrt (μ i))).card := by
    let S : Set (Fin n) := {i : Fin n | 0 < μ i}
    have h_range : LinearMap.range (T.adjoint ∘ₗ T) =
        Submodule.span 𝕜 ((fun i : Fin n => b i) '' S) :=
      range_gram_eq_span_pos T b μ h_nonneg h_eig
    have h_li : LinearIndependent 𝕜 (fun i : S => b i) :=
      b.toBasis.linearIndependent.comp (Subtype.val : S → Fin n) Subtype.val_injective
    have h_eq_range : Submodule.span 𝕜 ((fun i : Fin n => b i) '' S) =
        Submodule.span 𝕜 (Set.range (fun i : S => b i)) := by
      congr 1
      ext x
      simp [S]
    calc
      Module.finrank 𝕜 (LinearMap.range T)
          = Module.finrank 𝕜 (LinearMap.range (T.adjoint ∘ₗ T)) :=
            (finrank_range_gram_eq T).symm
      _ = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range (fun i : S => b i))) := by
            rw [h_range, h_eq_range]
      _ = Fintype.card S := finrank_span_eq_card h_li
      _ = (Finset.univ.filter (fun i : Fin n => 0 < μ i)).card := by
            simp [S, Fintype.card_subtype]
      _ = (Finset.univ.filter (fun i : Fin n => 0 < Real.sqrt (μ i))).card := by
            congr 1
            ext i
            simp
  -- Milestone 3: Prove part (a) using the null-space criterion and the eigenbasis.
  have h_inj : Function.Injective T ↔ ∀ i : Fin n, Real.sqrt (μ i) ≠ 0 := by
    constructor
    · intro hT i
      rw [h_sqrt_ne_zero_iff i]
      by_contra h_not_pos
      have h_zero : μ i = 0 := le_antisymm (not_lt.mp h_not_pos) (h_nonneg i)
      have h_ker_G : b i ∈ LinearMap.ker (T.adjoint ∘ₗ T) := by
        rw [LinearMap.mem_ker, h_eig i, h_zero]
        simp
      have h_ker_T : b i ∈ LinearMap.ker T := by
        rw [← ker_gram_eq_ker T]
        exact h_ker_G
      have h_eq_zero : b i = 0 := hT (by simpa [LinearMap.mem_ker] using h_ker_T)
      have h_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [h_eq_zero, norm_zero] at h_norm
      norm_num at h_norm
    · intro h_pos
      rw [← LinearMap.ker_eq_bot, ← ker_gram_eq_ker T, Submodule.eq_bot_iff]
      intro v hv
      have h_repr : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
      have h_G_zero : (T.adjoint ∘ₗ T) v = 0 := LinearMap.mem_ker.mp hv
      have h_sum : ∑ i : Fin n, (b.repr v i * (μ i : 𝕜)) • b i = 0 := by
        rw [h_repr, map_sum] at h_G_zero
        calc
          ∑ i : Fin n, (b.repr v i * (μ i : 𝕜)) • b i
              = ∑ i : Fin n, b.repr v i • (μ i : 𝕜) • b i := by
                congr 1; ext i; rw [smul_smul]
          _ = ∑ i : Fin n, (T.adjoint ∘ₗ T) (b.repr v i • b i) := by
                congr 1; ext i; rw [map_smul, h_eig i]
          _ = 0 := h_G_zero
      rw [h_repr]
      refine Finset.sum_eq_zero ?_
      intro i _
      have h_coord : b.repr v i * (μ i : 𝕜) = 0 := by
        have h_li := b.toBasis.linearIndependent
        exact Fintype.linearIndependent_iff.mp h_li (fun j => b.repr v j * (μ j : 𝕜)) h_sum i
      have h_mu_pos : 0 < μ i := (h_sqrt_ne_zero_iff i).mp (h_pos i)
      have h_mu_ne : (μ i : 𝕜) ≠ 0 := by exact_mod_cast (ne_of_gt h_mu_pos)
      have h_coeff : b.repr v i = 0 := (mul_eq_zero.mp h_coord).resolve_right h_mu_ne
      simp [h_coeff]
  -- Milestone 4: Prove part (c) by combining part (b) with full-dimension range equality.
  have h_surj :
      Function.Surjective T ↔
        (Finset.univ.filter (fun i : Fin n => 0 < Real.sqrt (μ i))).card =
          Module.finrank 𝕜 W := by
    rw [← h_rank, ← LinearMap.range_eq_top]
    constructor
    · intro h_top
      rw [h_top, finrank_top]
    · intro h_dim
      exact Submodule.eq_top_of_finrank_eq h_dim
  exact ⟨h_inj, h_rank, h_surj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `rank_injectivity_surjectivity_via_singular_values` are
jointly satisfiable by the identity map on a non-trivial Euclidean space `EuclideanSpace ℝ (Fin 2)`.
-/
lemma rank_injectivity_surjectivity_via_singular_values_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (μ : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 ≤ μ i) ∧
      (∀ i : Fin 2, (T.adjoint ∘ₗ T) (b i) = (μ i : ℝ) • b i) ∧
      (∃ i : Fin 2, 0 < Real.sqrt (μ i)) := by
  refine ⟨LinearMap.id, EuclideanSpace.basisFun (Fin 2) ℝ, fun _ => 1, ?_, ?_, ?_⟩
  · intro _
    norm_num
  · intro i
    simp
  · refine ⟨0, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.rank_injectivity_surjectivity_via_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_injectivity_surjectivity_via_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.rank_injectivity_surjectivity_via_singular_values_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_injectivity_surjectivity_via_singular_values_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
