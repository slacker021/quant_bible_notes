-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 3 - Positive Operators
# Target: Theorem: Uniqueness of the Positive Square Root
# Markdown Proof: [[Proof of Uniqueness of the Positive Square Root]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm 7.36
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`, which unify the real and
  complex finite-dimensional inner product space cases.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that every real eigenvalue of a positive operator on a finite-dimensional
inner product space is nonnegative.
-/
private lemma positive_eigenvalue_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {R : V →ₗ[𝕜] V} (hR : R.IsPositive)
    {v : V} {μ : ℝ} (hv : v ≠ 0) (heig : R v = (μ : 𝕜) • v) :
    0 ≤ μ := by
  have h_pos : 0 ≤ RCLike.re (⟪R v, v⟫_𝕜) := hR.2 v
  rw [heig, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K] at h_pos
  have h_re : RCLike.re ((μ : 𝕜) * (‖v‖ : 𝕜) ^ 2) = μ * ‖v‖ ^ 2 := by
    rw [show (μ : 𝕜) * (‖v‖ : 𝕜) ^ 2 = ((μ * ‖v‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring]
    exact RCLike.ofReal_re (μ * ‖v‖ ^ 2)
  rw [h_re] at h_pos
  have h_norm_pos : 0 < ‖v‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/--
Shows that any positive square root `R` of a positive operator `T` acts as
multiplication by `√ν` on every eigenvector of `T` with nonnegative eigenvalue `ν`.
-/
private lemma positive_sqrt_action_on_eigenvector
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {T R : V →ₗ[𝕜] V}
    (hR : R.IsPositive) (h_sq : R * R = T)
    {v : V} {ν : ℝ} (_hν : 0 ≤ ν) (heig : T v = (ν : 𝕜) • v) :
    R v = (Real.sqrt ν : 𝕜) • v := by
  let hn : Module.finrank 𝕜 V = Module.finrank 𝕜 V := rfl
  let e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
    hR.1.eigenvectorBasis hn
  let μ : Fin (Module.finrank 𝕜 V) → ℝ :=
    hR.1.eigenvalues hn
  -- Milestone 1: Verify equality of inner products against every eigenbasis vector of `R`.
  apply e.repr.injective
  ext k
  simp only [OrthonormalBasis.repr_apply_apply]
  have h_ek_eig : R (e k) = (μ k : 𝕜) • e k := hR.1.apply_eigenvectorBasis hn k
  have h_ek_ne : e k ≠ 0 := e.orthonormal.ne_zero k
  have h_μk_nonneg : 0 ≤ μ k := positive_eigenvalue_nonneg hR h_ek_ne h_ek_eig
  have h_inner_R : ⟪e k, R v⟫_𝕜 = (μ k : 𝕜) * ⟪e k, v⟫_𝕜 := by
    calc
      ⟪e k, R v⟫_𝕜 = ⟪R (e k), v⟫_𝕜 := (hR.1 (e k) v).symm
      _ = ⟪(μ k : 𝕜) • e k, v⟫_𝕜 := by rw [h_ek_eig]
      _ = (μ k : 𝕜) * ⟪e k, v⟫_𝕜 := by
        rw [inner_smul_left, RCLike.conj_ofReal]
  have h_inner_T_left : ⟪e k, T v⟫_𝕜 = (ν : 𝕜) * ⟪e k, v⟫_𝕜 := by
    rw [heig, inner_smul_right]
  have h_inner_T_right : ⟪e k, T v⟫_𝕜 = ((μ k) ^ 2 : 𝕜) * ⟪e k, v⟫_𝕜 := by
    calc
      ⟪e k, T v⟫_𝕜 = ⟪e k, (R * R) v⟫_𝕜 := by rw [h_sq]
      _ = ⟪e k, R (R v)⟫_𝕜 := rfl
      _ = ⟪R (e k), R v⟫_𝕜 := (hR.1 (e k) (R v)).symm
      _ = ⟪(μ k : 𝕜) • e k, R v⟫_𝕜 := by rw [h_ek_eig]
      _ = (μ k : 𝕜) * ⟪e k, R v⟫_𝕜 := by
        rw [inner_smul_left, RCLike.conj_ofReal]
      _ = (μ k : 𝕜) * ((μ k : 𝕜) * ⟪e k, v⟫_𝕜) := by rw [h_inner_R]
      _ = ((μ k) ^ 2 : 𝕜) * ⟪e k, v⟫_𝕜 := by ring
  -- Milestone 2: Deduce `⟪e k, v⟫ = 0` or `μ k = √ν`.
  have h_diff : ((ν : 𝕜) - ((μ k) ^ 2 : 𝕜)) * ⟪e k, v⟫_𝕜 = 0 := by
    calc
      ((ν : 𝕜) - ((μ k) ^ 2 : 𝕜)) * ⟪e k, v⟫_𝕜
          = (ν : 𝕜) * ⟪e k, v⟫_𝕜 - ((μ k) ^ 2 : 𝕜) * ⟪e k, v⟫_𝕜 := by ring
      _ = ⟪e k, T v⟫_𝕜 - ⟪e k, T v⟫_𝕜 := by rw [← h_inner_T_left, ← h_inner_T_right]
      _ = 0 := sub_self _
  rw [h_inner_R, inner_smul_right]
  rcases mul_eq_zero.mp h_diff with h_eig_eq | h_orth
  · have h_cast : ((ν - (μ k) ^ 2 : ℝ) : 𝕜) = 0 := by
      push_cast
      exact h_eig_eq
    have h_sq_eq : (μ k) ^ 2 = ν := by
      have h_real : ν - (μ k) ^ 2 = 0 := RCLike.ofReal_eq_zero.mp h_cast
      linarith
    have h_μk_eq : μ k = Real.sqrt ν := by
      rw [← h_sq_eq, Real.sqrt_sq h_μk_nonneg]
    rw [h_μk_eq]
  · rw [h_orth, mul_zero, mul_zero]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a positive operator on a finite-dimensional inner product space
over `ℝ` or `ℂ` has at most one positive square root.
-/
theorem uniqueness_of_positive_square_root
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T R₁ R₂ : V →ₗ[𝕜] V)
    (hT : T.IsPositive)
    (hR₁ : R₁.IsPositive)
    (hR₂ : R₂.IsPositive)
    (h_sq₁ : R₁ * R₁ = T)
    (h_sq₂ : R₂ * R₂ = T) :
    R₁ = R₂ := by
  -- Milestone 1: Obtain an orthonormal eigenbasis of `T` via the Spectral Theorem.
  let hn : Module.finrank 𝕜 V = Module.finrank 𝕜 V := rfl
  let u : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
    hT.1.eigenvectorBasis hn
  let ν : Fin (Module.finrank 𝕜 V) → ℝ :=
    hT.1.eigenvalues hn
  -- Milestone 2: Show that `R₁` and `R₂` agree on every basis vector `u j`.
  apply u.toBasis.ext
  intro j
  have h_uj_eig : T (u j) = (ν j : 𝕜) • u j := hT.1.apply_eigenvectorBasis hn j
  have h_νj_nonneg : 0 ≤ ν j :=
    positive_eigenvalue_nonneg hT (u.orthonormal.ne_zero j) h_uj_eig
  calc
    R₁ (u j) = (Real.sqrt (ν j) : 𝕜) • u j :=
      positive_sqrt_action_on_eigenvector hR₁ h_sq₁ h_νj_nonneg h_uj_eig
    _ = R₂ (u j) :=
      (positive_sqrt_action_on_eigenvector hR₂ h_sq₂ h_νj_nonneg h_uj_eig).symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `uniqueness_of_positive_square_root` are jointly
satisfiable by the non-zero diagonal operator `(x₁, x₂) ↦ (4x₁, 9x₂)` on `ℝ²`
with positive square root `(x₁, x₂) ↦ (2x₁, 3x₂)`.
-/
lemma uniqueness_of_positive_square_root_witness :
    ∃ (T R₁ R₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      T.IsPositive ∧
      R₁.IsPositive ∧
      R₂.IsPositive ∧
      R₁ * R₁ = T ∧
      R₂ * R₂ = T := by
  let scale2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 2 * x i else 3 * x i)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  let scale4 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 4 * x i else 9 * x i)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp <;> ring }
  have h_scale2_pos : scale2.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [scale2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [scale2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h_scale4_pos : scale4.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [scale4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      ring
    · intro x
      simp [scale4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h_sq : scale2 * scale2 = scale4 := by
    ext x i
    fin_cases i <;> simp [scale2, scale4] <;> ring
  have h_ne : scale4 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun f => f (EuclideanSpace.single 0 1) 0) h
    simp [scale4] at h0
  exact ⟨scale4, scale2, scale2, h_ne, h_scale4_pos, h_scale2_pos, h_scale2_pos, h_sq, h_sq⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.uniqueness_of_positive_square_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_positive_square_root

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.uniqueness_of_positive_square_root_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_positive_square_root_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
