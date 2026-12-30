-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 3 - Positive Operators
# Target: Theorem: Polynomial Representation and Kernel-Range Invariance
  of the Positive Square Root
# Markdown Proof: [[Proof of Polynomial Representation and Kernel-Range Invariance
  of the Positive Square Root]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm 7.36 / Prop 7.37
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`, which unify the real and
  complex finite-dimensional inner product space cases.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped InnerProductSpace BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that every real eigenvalue of a positive operator on an inner product space
is nonnegative.
-/
private lemma positive_eigenvalue_nonneg_of_isPositive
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
  have h_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/--
Shows that any positive square root `R` of a positive operator `T` acts as
multiplication by `√ν` on every eigenvector of `T` with nonnegative eigenvalue `ν`.
-/
private lemma sqrt_action_on_eigenvector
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
  apply e.repr.injective
  ext k
  simp only [OrthonormalBasis.repr_apply_apply]
  have h_ek_eig : R (e k) = (μ k : 𝕜) • e k := hR.1.apply_eigenvectorBasis hn k
  have h_μk_nonneg : 0 ≤ μ k :=
    positive_eigenvalue_nonneg_of_isPositive hR (e.orthonormal.ne_zero k) h_ek_eig
  have h_inner_R : ⟪e k, R v⟫_𝕜 = (μ k : 𝕜) * ⟪e k, v⟫_𝕜 := by
    calc
      ⟪e k, R v⟫_𝕜 = ⟪R (e k), v⟫_𝕜 := (hR.1 (e k) v).symm
      _ = ⟪(μ k : 𝕜) • e k, v⟫_𝕜 := by rw [h_ek_eig]
      _ = (μ k : 𝕜) * ⟪e k, v⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]
  have h_inner_T_left : ⟪e k, T v⟫_𝕜 = (ν : 𝕜) * ⟪e k, v⟫_𝕜 := by
    rw [heig, inner_smul_right]
  have h_inner_T_right : ⟪e k, T v⟫_𝕜 = ((μ k) ^ 2 : 𝕜) * ⟪e k, v⟫_𝕜 := by
    calc
      ⟪e k, T v⟫_𝕜 = ⟪e k, (R * R) v⟫_𝕜 := by rw [h_sq]
      _ = ⟪e k, R (R v)⟫_𝕜 := rfl
      _ = ⟪R (e k), R v⟫_𝕜 := (hR.1 (e k) (R v)).symm
      _ = ⟪(μ k : 𝕜) • e k, R v⟫_𝕜 := by rw [h_ek_eig]
      _ = (μ k : 𝕜) * ⟪e k, R v⟫_𝕜 := by rw [inner_smul_left, RCLike.conj_ofReal]
      _ = (μ k : 𝕜) * ((μ k : 𝕜) * ⟪e k, v⟫_𝕜) := by rw [h_inner_R]
      _ = ((μ k) ^ 2 : 𝕜) * ⟪e k, v⟫_𝕜 := by ring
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

/--
Computes the action of `aeval T q` on an eigenvector `v` of `T` with eigenvalue `c`.
-/
private lemma aeval_apply_eigenvector
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V) (q : Polynomial 𝕜) (v : V) (c : 𝕜)
    (heig : T v = c • v) :
    Polynomial.aeval T q v = Polynomial.eval c q • v := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp [map_add, Polynomial.eval_add, add_smul, hp, hr]
  | monomial n a =>
    have h_pow : (T ^ n) v = (c ^ n) • v := by
      induction n with
      | zero => simp
      | succ k ih =>
        calc
          (T ^ (k + 1)) v = (T * T ^ k) v := by rw [pow_succ']
          _ = T ((T ^ k) v) := rfl
          _ = T ((c ^ k) • v) := by rw [ih]
          _ = (c ^ k) • T v := map_smul T (c ^ k) v
          _ = (c ^ k) • (c • v) := by rw [heig]
          _ = (c ^ (k + 1)) • v := by rw [smul_smul, pow_succ]
    simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, h_pow, smul_smul, mul_comm]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for a positive operator `T` and its positive square root `R`
on a finite-dimensional inner product space over `ℝ` or `ℂ`:
1. `R` is a real polynomial in `T`,
2. `ker R = ker T`, and
3. `range R = range T`.
-/
theorem polynomial_representation_and_kernel_range_invariance_of_positive_square_root
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T R : V →ₗ[𝕜] V)
    (hT : T.IsPositive)
    (hR : R.IsPositive)
    (h_sq : R * R = T) :
    (∃ p : Polynomial ℝ, R = Polynomial.aeval T (p.map (algebraMap ℝ 𝕜))) ∧
    LinearMap.ker R = LinearMap.ker T ∧
    LinearMap.range R = LinearMap.range T := by
  -- Milestone 1: Polynomial representation via Lagrange interpolation on distinct eigenvalues.
  have h_poly : ∃ p : Polynomial ℝ, R = Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) := by
    classical
    let hn : Module.finrank 𝕜 V = Module.finrank 𝕜 V := rfl
    let u : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V :=
      hT.1.eigenvectorBasis hn
    let ν : Fin (Module.finrank 𝕜 V) → ℝ :=
      hT.1.eigenvalues hn
    let s : Finset ℝ := Finset.univ.image ν
    let p : Polynomial ℝ :=
      ∑ μ ∈ s, Polynomial.C (Real.sqrt μ) *
        ∏ τ ∈ s.erase μ, (Polynomial.C ((μ - τ)⁻¹) * (Polynomial.X - Polynomial.C τ))
    have h_eval : ∀ r ∈ s, Polynomial.eval r p = Real.sqrt r := by
      intro r hr
      change Polynomial.evalRingHom r p = Real.sqrt r
      simp only [p, map_sum, map_mul, map_prod, map_sub,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.sum_eq_single r]
      · have h_prod_one :
            ∏ τ ∈ s.erase r, (r - τ)⁻¹ * (r - τ) = 1 := by
          refine Finset.prod_eq_one ?_
          intro τ hτ
          have hne : r - τ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hτ).symm
          exact inv_mul_cancel₀ hne
        rw [h_prod_one, mul_one]
      · intro μ hμ hμr
        have h_mem : r ∈ s.erase μ := Finset.mem_erase.mpr ⟨hμr.symm, hr⟩
        have h_prod_zero :
            ∏ τ ∈ s.erase μ, (μ - τ)⁻¹ * (r - τ) = 0 := by
          refine Finset.prod_eq_zero h_mem ?_
          simp
        rw [h_prod_zero, mul_zero]
      · intro h_not_mem
        exact (h_not_mem hr).elim
    refine ⟨p, ?_⟩
    apply u.toBasis.ext
    intro k
    have h_uk_eig : T (u k) = (ν k : 𝕜) • u k := hT.1.apply_eigenvectorBasis hn k
    have h_νk_nonneg : 0 ≤ ν k :=
      positive_eigenvalue_nonneg_of_isPositive hT (u.orthonormal.ne_zero k) h_uk_eig
    have h_mem_s : ν k ∈ s := Finset.mem_image_of_mem ν (Finset.mem_univ k)
    have h_eval_map :
        Polynomial.eval (ν k : 𝕜) (p.map (algebraMap ℝ 𝕜)) = (Real.sqrt (ν k) : 𝕜) := by
      rw [Polynomial.eval_map_apply, h_eval (ν k) h_mem_s]
    calc
      R (u k) = (Real.sqrt (ν k) : 𝕜) • u k :=
        sqrt_action_on_eigenvector hR h_sq h_νk_nonneg h_uk_eig
      _ = Polynomial.eval (ν k : 𝕜) (p.map (algebraMap ℝ 𝕜)) • u k := by rw [h_eval_map]
      _ = Polynomial.aeval T (p.map (algebraMap ℝ 𝕜)) (u k) :=
        (aeval_apply_eigenvector T (p.map (algebraMap ℝ 𝕜)) (u k) (ν k : 𝕜) h_uk_eig).symm
  -- Milestone 2: Kernel invariance (`ker R = ker T`).
  have h_ker : LinearMap.ker R = LinearMap.ker T := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      calc
        T v = (R * R) v := by rw [← h_sq]
        _ = R (R v) := rfl
        _ = R 0 := by rw [hv]
        _ = 0 := map_zero R
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have h_inner_zero : ⟪R v, R v⟫_𝕜 = 0 := by
        calc
          ⟪R v, R v⟫_𝕜 = ⟪R (R v), v⟫_𝕜 := (hR.1 (R v) v).symm
          _ = ⟪(R * R) v, v⟫_𝕜 := rfl
          _ = ⟪T v, v⟫_𝕜 := by rw [h_sq]
          _ = ⟪0, v⟫_𝕜 := by rw [hv]
          _ = 0 := inner_zero_left v
      exact inner_self_eq_zero.mp h_inner_zero
  -- Milestone 3: Range invariance (`range R = range T`).
  have h_range : LinearMap.range R = LinearMap.range T := by
    have h_le : LinearMap.range T ≤ LinearMap.range R := by
      rintro _ ⟨v, rfl⟩
      exact ⟨R v, by rw [← h_sq]; rfl⟩
    have h_finrank_eq :
        Module.finrank 𝕜 (LinearMap.range T) = Module.finrank 𝕜 (LinearMap.range R) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker T
      have h2 := LinearMap.finrank_range_add_finrank_ker R
      rw [h_ker] at h2
      omega
    exact (Submodule.eq_of_le_of_finrank_eq h_le h_finrank_eq).symm
  exact ⟨h_poly, h_ker, h_range⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of
`polynomial_representation_and_kernel_range_invariance_of_positive_square_root`
are jointly satisfiable by the non-zero operator `T(x₁, x₂) = (4x₁, 0)` on `ℝ²`
with positive square root `R(x₁, x₂) = (2x₁, 0)`.
-/
lemma polynomial_representation_and_kernel_range_invariance_of_positive_square_root_witness :
    ∃ (T R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      T.IsPositive ∧
      R.IsPositive ∧
      R * R = T := by
  let scale2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 2 * x i else 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp
        ring }
  let scale4 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then 4 * x i else 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp
        ring }
  have h_scale2_pos : scale2.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [scale2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      ring
    · intro x
      simp [scale2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      nlinarith [sq_nonneg (x 0)]
  have h_scale4_pos : scale4.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro x y
      simp [scale4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      ring
    · intro x
      simp [scale4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      nlinarith [sq_nonneg (x 0)]
  have h_sq : scale2 * scale2 = scale4 := by
    ext x i
    fin_cases i <;> simp [scale2, scale4]
    ring
  have h_ne : scale4 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun f => f (EuclideanSpace.single 0 1) 0) h
    simp [scale4] at h0
  exact ⟨scale4, scale2, h_ne, h_scale4_pos, h_scale2_pos, h_sq⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.polynomial_representation_and_kernel_range_invariance_of_positive_square_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_representation_and_kernel_range_invariance_of_positive_square_root

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.polynomial_representation_and_kernel_range_invariance_of_positive_square_root_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_representation_and_kernel_range_invariance_of_positive_square_root_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
