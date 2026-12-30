-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 7
# Chapter: Chapter 2 - The Spectral Theorem
# Target: Proposition: Rayleigh Quotient Bounds and Spectral Residual Localization
# Markdown Proof: [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`),
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open scoped BigOperators InnerProductSpace

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the Rayleigh quotient of a linear operator `T` at a vector `v` over an
`RCLike` inner product space, taking the real part of `⟪T v, v⟫` divided by `‖v‖ ^ 2`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7.
-/
noncomputable def rayleighQuotient {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V) (v : V) : ℝ :=
  RCLike.re (inner 𝕜 (T v) v) / ‖v‖ ^ 2

/--
Verifies that `rayleighQuotient` reduces to the eigenvalue `μ` when evaluated
at a nonzero eigenvector with `T v = (μ : 𝕜) • v`.
-/
lemma rayleigh_quotient_eigenvector {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V) (v : V) (μ : ℝ)
    (hv : v ≠ 0) (heig : T v = (μ : 𝕜) • v) :
    rayleighQuotient T v = μ := by
  have h_norm_pos : 0 < ‖v‖ ^ 2 := by positivity
  have h_norm_ne : ‖v‖ ^ 2 ≠ 0 := ne_of_gt h_norm_pos
  have h_inner : inner 𝕜 (T v) v = (μ : 𝕜) * (‖v‖ ^ 2 : 𝕜) := by
    rw [heig, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [RCLike.conj_ofReal]
  have h_re : RCLike.re (inner 𝕜 (T v) v) = μ * ‖v‖ ^ 2 := by
    rw [h_inner]
    simp [RCLike.ofReal_re]
  calc
    rayleighQuotient T v = RCLike.re (inner 𝕜 (T v) v) / ‖v‖ ^ 2 := rfl
    _ = (μ * ‖v‖ ^ 2) / ‖v‖ ^ 2 := by rw [h_re]
    _ = μ := by field_simp [h_norm_ne]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands the real part of `⟪T v, v⟫` in the orthonormal eigenbasis of a symmetric operator.
-/
private lemma inner_apply_self_eq_sum_eigenvalues {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} {T : V →ₗ[𝕜] V} (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 V = n)
    (v : V) :
    RCLike.re (inner 𝕜 (T v) v) =
      ∑ j : Fin n, hT.eigenvalues hn j * ‖inner 𝕜 (hT.eigenvectorBasis hn j) v‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  have h_expand : v = ∑ j : Fin n, inner 𝕜 (b j) v • b j := (b.sum_repr' v).symm
  have h_Tv : T v = ∑ j : Fin n, ((hT.eigenvalues hn j : 𝕜) * inner 𝕜 (b j) v) • b j := by
    calc
      T v = T (∑ j : Fin n, inner 𝕜 (b j) v • b j) := by rw [← h_expand]
      _ = ∑ j : Fin n, inner 𝕜 (b j) v • T (b j) := by simp [map_sum, map_smul]
      _ = ∑ j : Fin n, inner 𝕜 (b j) v • ((hT.eigenvalues hn j : 𝕜) • b j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT.apply_eigenvectorBasis hn j]
      _ = ∑ j : Fin n, ((hT.eigenvalues hn j : 𝕜) * inner 𝕜 (b j) v) • b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm]
  have h_inner : inner 𝕜 (T v) v =
      ∑ j : Fin n, (hT.eigenvalues hn j : 𝕜) * (‖inner 𝕜 (b j) v‖ ^ 2 : 𝕜) := by
    rw [h_Tv, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, map_mul, RCLike.conj_ofReal, inner_conj_symm, mul_assoc,
      mul_comm (inner 𝕜 v (b j)), ← inner_conj_symm v (b j), RCLike.mul_conj]
  rw [h_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.ofReal_re]

-- Zone 5: Primary Target Theorems
/--
Establishes spectral residual localization: if `v` is a unit vector and
`‖T v - lam • v‖ < ε` for a self-adjoint operator `T` on a nonzero finite-dimensional
inner product space, then there exists an eigenvalue `λ_k` of `T` such that
`‖lam - (λ_k : 𝕜)‖ < ε`.
-/
theorem spectral_residual_localization {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} (hn_pos : 0 < n)
    (T : V →ₗ[𝕜] V) (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 V = n)
    (v : V) (lam : 𝕜) (ε : ℝ)
    (h_unit : ‖v‖ = 1) (h_eps : 0 < ε) (h_res : ‖T v - lam • v‖ < ε) :
    ∃ k : Fin n, ‖lam - (hT.eigenvalues hn k : 𝕜)‖ < ε := by
  set b := hT.eigenvectorBasis hn
  have h_nonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
    exact ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  -- Milestone 1: Choose an index attaining the minimum distance to `lam`.
  obtain ⟨k, _, hk_min⟩ :=
    Finset.exists_min_image Finset.univ (fun j : Fin n => ‖lam - (hT.eigenvalues hn j : 𝕜)‖)
      h_nonempty
  refine ⟨k, ?_⟩
  set δ := ‖lam - (hT.eigenvalues hn k : 𝕜)‖
  have h_δ_nonneg : 0 ≤ δ := norm_nonneg _
  -- Milestone 2: Expand the residual in the orthonormal eigenbasis.
  have h_expand : v = ∑ j : Fin n, inner 𝕜 (b j) v • b j := (b.sum_repr' v).symm
  have h_res_vec : T v - lam • v =
      ∑ j : Fin n, (((hT.eigenvalues hn j : 𝕜) - lam) * inner 𝕜 (b j) v) • b j := by
    calc
      T v - lam • v = T (∑ j : Fin n, inner 𝕜 (b j) v • b j) -
          lam • (∑ j : Fin n, inner 𝕜 (b j) v • b j) := by
        rw [← h_expand]
      _ = (∑ j : Fin n, inner 𝕜 (b j) v • ((hT.eigenvalues hn j : 𝕜) • b j)) -
          (∑ j : Fin n, (lam * inner 𝕜 (b j) v) • b j) := by
        congr 1
        · simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hT.apply_eigenvectorBasis hn j]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]
      _ = ∑ j : Fin n, (((hT.eigenvalues hn j : 𝕜) - lam) * inner 𝕜 (b j) v) • b j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, mul_comm (inner 𝕜 (b j) v), ← sub_smul, ← sub_mul]
  -- Milestone 3: Apply Parseval's identity to the residual and to `v`.
  have h_parseval_res : ‖T v - lam • v‖ ^ 2 =
      ∑ j : Fin n, ‖(hT.eigenvalues hn j : 𝕜) - lam‖ ^ 2 * ‖inner 𝕜 (b j) v‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (T v - lam • v)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_coord : inner 𝕜 (b j) (T v - lam • v) =
        ((hT.eigenvalues hn j : 𝕜) - lam) * inner 𝕜 (b j) v := by
      rw [h_res_vec, inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
        simp
      · intro i _ hij
        rw [inner_smul_right, b.orthonormal.2 hij.symm, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h_coord, norm_mul, mul_pow]
  have h_parseval_v : ∑ j : Fin n, ‖inner 𝕜 (b j) v‖ ^ 2 = 1 := by
    have h := b.sum_sq_norm_inner_right v
    rw [h_unit] at h
    simpa using h
  -- Milestone 4: Lower bound the residual squared by `δ ^ 2`.
  have h_sq_ge : δ ^ 2 ≤ ‖T v - lam • v‖ ^ 2 := by
    calc
      δ ^ 2 = δ ^ 2 * 1 := by ring
      _ = δ ^ 2 * ∑ j : Fin n, ‖inner 𝕜 (b j) v‖ ^ 2 := by rw [h_parseval_v]
      _ = ∑ j : Fin n, δ ^ 2 * ‖inner 𝕜 (b j) v‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin n, ‖(hT.eigenvalues hn j : 𝕜) - lam‖ ^ 2 * ‖inner 𝕜 (b j) v‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h_le : δ ≤ ‖(hT.eigenvalues hn j : 𝕜) - lam‖ := by
          rw [norm_sub_rev]
          exact hk_min j (Finset.mem_univ j)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_δ_nonneg h_le 2) (sq_nonneg _)
      _ = ‖T v - lam • v‖ ^ 2 := h_parseval_res.symm
  have h_sq_lt : ‖T v - lam • v‖ ^ 2 < ε ^ 2 :=
    pow_lt_pow_left₀ h_res (norm_nonneg _) (by norm_num)
  nlinarith

/--
Establishes the Rayleigh–Ritz extrema bounds: for every nonzero vector `v` in a
nonzero finite-dimensional inner product space, the Rayleigh quotient of a
self-adjoint operator `T` lies between its smallest and largest eigenvalues.
-/
theorem rayleigh_ritz_bounds {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ} (hn_pos : 0 < n)
    (T : V →ₗ[𝕜] V) (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 V = n)
    (v : V) (hv : v ≠ 0) :
    hT.eigenvalues hn ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ ≤ rayleighQuotient T v ∧
      rayleighQuotient T v ≤ hT.eigenvalues hn ⟨0, hn_pos⟩ := by
  set b := hT.eigenvectorBasis hn
  set lam_min := hT.eigenvalues hn ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  set lam_max := hT.eigenvalues hn ⟨0, hn_pos⟩
  have h_norm_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
  have h_parseval : ∑ j : Fin n, ‖inner 𝕜 (b j) v‖ ^ 2 = ‖v‖ ^ 2 :=
    b.sum_sq_norm_inner_right v
  have h_re : RCLike.re (inner 𝕜 (T v) v) =
      ∑ j : Fin n, hT.eigenvalues hn j * ‖inner 𝕜 (b j) v‖ ^ 2 :=
    inner_apply_self_eq_sum_eigenvalues hT hn v
  have h_anti := hT.eigenvalues_antitone hn
  constructor
  · -- Lower bound: `λ_min ≤ R_T(v)`.
    rw [rayleighQuotient, le_div_iff₀ h_norm_sq_pos, h_re, ← h_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_le : j ≤ ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ := by
      exact Nat.le_sub_one_of_lt j.isLt
    exact mul_le_mul_of_nonneg_right (h_anti hj_le) (sq_nonneg _)
  · -- Upper bound: `R_T(v) ≤ λ_max`.
    rw [rayleighQuotient, div_le_iff₀ h_norm_sq_pos, h_re, ← h_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj_ge : (⟨0, hn_pos⟩ : Fin n) ≤ j := Nat.zero_le j.val
    exact mul_le_mul_of_nonneg_right (h_anti hj_ge) (sq_nonneg _)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `spectral_residual_localization` and
`rayleigh_ritz_bounds` are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)`
with a non-scalar self-adjoint diagonal operator `diag(3, 1)`.
-/
lemma rayleigh_quotient_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : T.IsSymmetric)
      (v : EuclideanSpace ℝ (Fin 2))
      (lam ε : ℝ),
      0 < (2 : ℕ) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      ‖v‖ = 1 ∧
      0 < ε ∧
      ‖T v - lam • v‖ < ε ∧
      hT = hT ∧
      (∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2), u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        rayleighQuotient T u₁ ≠ rayleighQuotient T u₂) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![3 * x 0, x 1]
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro r x; ext i; fin_cases i <;> simp [mul_left_comm] }
  have hT : T.IsSymmetric := by
    intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨T, hT, e0, (31 : ℝ) / 10, (2 : ℝ) / 10, by norm_num, ?_, ?_, by norm_num, ?_, rfl, ?_⟩
  · simp
  · rw [EuclideanSpace.norm_eq]
    simp [e0]
  · have h_diff : T e0 - ((31 : ℝ) / 10) • e0 = WithLp.toLp 2 ![-(1 : ℝ) / 10, 0] := by
      ext i; fin_cases i
      · simp [T, e0]; norm_num
      · simp [T, e0]
    rw [h_diff, EuclideanSpace.norm_eq]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, gt_iff_lt]
    rw [Real.sqrt_sq_eq_abs]
    norm_num
  · refine ⟨e0, e1, ?_, ?_, ?_⟩
    · intro h
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      simp [e0] at this
    · intro h
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
      simp [e1] at this
    · have h0 : T e0 = (3 : ℝ) • e0 := by ext i; fin_cases i <;> simp [T, e0]
      have h1 : T e1 = (1 : ℝ) • e1 := by ext i; fin_cases i <;> simp [T, e1]
      have he0_ne : e0 ≠ 0 := by
        intro h
        have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
        simp [e0] at this
      have he1_ne : e1 ≠ 0 := by
        intro h
        have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
        simp [e1] at this
      rw [rayleigh_quotient_eigenvector T e0 3 he0_ne h0,
          rayleigh_quotient_eigenvector T e1 1 he1_ne h1]
      norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.rayleigh_quotient_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_quotient_eigenvector

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_residual_localization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_residual_localization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.rayleigh_ritz_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_ritz_bounds

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.rayleigh_quotient_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayleigh_quotient_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
