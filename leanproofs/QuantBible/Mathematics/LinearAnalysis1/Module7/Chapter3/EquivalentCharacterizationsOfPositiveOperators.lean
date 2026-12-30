-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 3: Positive Operators
# Target: Theorem: Equivalent Characterizations of Positive Operators
# Markdown Proof: [[Proof of Equivalent Characterizations of Positive Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.38
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`),
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

open scoped BigOperators InnerProductSpace Matrix

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear operator defined by real scalar action on an orthonormal
basis is self-adjoint (symmetric).
-/
private lemma isSymmetric_of_diagonal_action
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
    (s : Fin (Module.finrank 𝕜 V) → ℝ)
    (R : V →ₗ[𝕜] V)
    (hR : ∀ i, R (e i) = (s i : 𝕜) • e i) :
    R.IsSymmetric := by
  intro u v
  have hRu : R u = ∑ i, (e.repr u i * (s i : 𝕜)) • e i := by
    conv_lhs => rw [← e.sum_repr' u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hR i, smul_smul, ← e.repr_apply_apply]
  have hRv : R v = ∑ i, (e.repr v i * (s i : 𝕜)) • e i := by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hR i, smul_smul, ← e.repr_apply_apply]
  rw [hRu, hRv]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    map_mul, RCLike.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.repr_apply_apply, e.repr_apply_apply, inner_conj_symm]
  ring

/--
Shows that the quadratic form of a linear operator with nonnegative real
diagonal action on an orthonormal basis is nonnegative.
-/
private lemma re_inner_nonneg_of_diagonal_action
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
    (s : Fin (Module.finrank 𝕜 V) → ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (R : V →ₗ[𝕜] V)
    (hR : ∀ i, R (e i) = (s i : 𝕜) • e i)
    (v : V) :
    0 ≤ RCLike.re (inner 𝕜 (R v) v) := by
  have hRv : R v = ∑ i, (e.repr v i * (s i : 𝕜)) • e i := by
    conv_lhs => rw [← e.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hR i, smul_smul, ← e.repr_apply_apply]
  have h_inner : inner 𝕜 (R v) v = ∑ i, ((s i * ‖e.repr v i‖ ^ 2 : ℝ) : 𝕜) := by
    have hv_repr : v = ∑ j, e.repr v j • e j := by
      conv_lhs => rw [← e.sum_repr' v]
      simp only [← e.repr_apply_apply]
    calc
      inner 𝕜 (R v) v
          = inner 𝕜 (∑ i, (e.repr v i * (s i : 𝕜)) • e i) (∑ j, e.repr v j • e j) := by
              rw [hRv, ← hv_repr]
      _ = ∑ i, (starRingEnd 𝕜) (e.repr v i) * (s i : 𝕜) * e.repr v i := by
              simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
                map_mul, RCLike.conj_ofReal]
              refine Finset.sum_congr rfl fun i _ => ?_
              have h_inner_sum :
                  ∑ x, (starRingEnd 𝕜) (e.repr v x) * (s x : 𝕜) * ⟪e x, e i⟫_𝕜
                  = (starRingEnd 𝕜) (e.repr v i) * (s i : 𝕜) := by
                simp only [orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [h_inner_sum]
              ring
      _ = ∑ i, ((s i * ‖e.repr v i‖ ^ 2 : ℝ) : 𝕜) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have h_norm : (starRingEnd 𝕜) (e.repr v i) * e.repr v i = (‖e.repr v i‖ ^ 2 : ℝ) := by
                rw [RCLike.conj_mul]
                norm_cast
              calc
                (starRingEnd 𝕜) (e.repr v i) * (s i : 𝕜) * e.repr v i
                    = (s i : 𝕜) * ((starRingEnd 𝕜) (e.repr v i) * e.repr v i) := by ring
                _ = (s i : 𝕜) * ((‖e.repr v i‖ ^ 2 : ℝ) : 𝕜) := by rw [h_norm]
                _ = ((s i * ‖e.repr v i‖ ^ 2 : ℝ) : 𝕜) := by rw [RCLike.ofReal_mul]
  rw [h_inner, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [RCLike.ofReal_re]
  exact mul_nonneg (hs i) (sq_nonneg _)

-- Zone 5: Primary Target Theorem
/--
Establishes the equivalence of the six standard characterizations of a positive
operator `T` on a finite-dimensional real or complex inner product space:
(a) `T` is self-adjoint with nonnegative quadratic form;
(b) `T` is self-adjoint with all eigenvalues real and nonnegative;
(c) `T` has a diagonal matrix with nonnegative real entries in some orthonormal basis;
(d) `T` admits a positive square root;
(e) `T` admits a self-adjoint square root;
(f) `T` admits a Gram factorization `T = R^* R`.
-/
theorem equivalent_characterizations_of_positive_operators
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    let condA := T.IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)
    let condB := T.IsSymmetric ∧
      ∀ μ : 𝕜, Module.End.HasEigenvalue T μ → ∃ r : ℝ, 0 ≤ r ∧ (r : 𝕜) = μ
    let condC := ∃ (e : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
      (d : Fin (Module.finrank 𝕜 V) → ℝ),
      (∀ i, 0 ≤ d i) ∧
      LinearMap.toMatrix e.toBasis e.toBasis T = Matrix.diagonal (fun i => (d i : 𝕜))
    let condD := ∃ R : V →ₗ[𝕜] V,
      (R.IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (R v) v)) ∧ R ∘ₗ R = T
    let condE := ∃ R : V →ₗ[𝕜] V, R.IsSymmetric ∧ R ∘ₗ R = T
    let condF := ∃ R : V →ₗ[𝕜] V, LinearMap.adjoint R ∘ₗ R = T
    (condA → condB) ∧ (condB → condC) ∧ (condC → condD) ∧
    (condD → condE) ∧ (condE → condF) ∧ (condF → condA) := by
  intro condA condB condC condD condE condF
  have hAB : condA → condB := by
    intro ⟨h_sym, h_nonneg⟩
    refine ⟨h_sym, ?_⟩
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hTv : T v = μ • v := hv.apply_eq_smul
    have h_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- Milestone 1: Eigenvalues of a self-adjoint operator are real.
    have h_im_zero : RCLike.im μ = 0 := by
      have h_eq : inner 𝕜 (T v) v = inner 𝕜 v (T v) := h_sym v v
      rw [hTv, inner_smul_left, inner_smul_right] at h_eq
      have h_vv_ne : (inner 𝕜 v v : 𝕜) ≠ 0 := by
        rw [inner_self_eq_norm_sq_to_K]
        exact_mod_cast ne_of_gt h_norm_pos
      have h_conj : (starRingEnd 𝕜) μ = μ := mul_right_cancel₀ h_vv_ne h_eq
      exact RCLike.conj_eq_iff_im.mp h_conj
    -- Milestone 2: Nonnegativity of the quadratic form yields `0 ≤ re μ`.
    have h_re_nonneg : 0 ≤ RCLike.re μ := by
      have h_quad : 0 ≤ RCLike.re (inner 𝕜 (T v) v) := h_nonneg v
      rw [hTv, inner_smul_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        RCLike.re_mul_ofReal, RCLike.conj_re] at h_quad
      exact nonneg_of_mul_nonneg_left h_quad h_norm_pos
    refine ⟨RCLike.re μ, h_re_nonneg, ?_⟩
    exact RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr h_im_zero)
  have hBC : condB → condC := by
    intro ⟨h_sym, h_eig⟩
    let e := h_sym.eigenvectorBasis rfl
    let d := h_sym.eigenvalues rfl
    have h_d_nonneg : ∀ i, 0 ≤ d i := by
      intro i
      have h_has_eig : Module.End.HasEigenvalue T (d i : 𝕜) :=
        h_sym.hasEigenvalue_eigenvalues rfl i
      obtain ⟨r, hr_nonneg, hr_eq⟩ := h_eig (d i : 𝕜) h_has_eig
      have : r = d i := by exact_mod_cast hr_eq
      rwa [← this]
    refine ⟨e, d, h_d_nonneg, ?_⟩
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, e.coe_toBasis_repr_apply, e.coe_toBasis]
    have h_apply : T (e j) = (d j : 𝕜) • e j := h_sym.apply_eigenvectorBasis rfl j
    rw [h_apply, e.repr_apply_apply, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hCD : condC → condD := by
    intro ⟨e, d, hd_nonneg, h_mat⟩
    have hTe : ∀ i, T (e i) = (d i : 𝕜) • e i := by
      intro i
      have h_repr : ∀ j, e.repr (T (e i)) j = if j = i then (d j : 𝕜) else 0 := by
        intro j
        have h_entry := congr_fun (congr_fun h_mat j) i
        rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply] at h_entry
        exact h_entry
      conv_lhs => rw [← e.sum_repr' (T (e i))]
      simp only [← e.repr_apply_apply, h_repr, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    let s : Fin (Module.finrank 𝕜 V) → ℝ := fun i => Real.sqrt (d i)
    have hs_nonneg : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg (d i)
    let R : V →ₗ[𝕜] V := e.toBasis.constr 𝕜 (fun i => (s i : 𝕜) • e i)
    have hRe : ∀ i, R (e i) = (s i : 𝕜) • e i := by
      intro i
      exact e.toBasis.constr_basis 𝕜 _ i
    have hR_sym : R.IsSymmetric := isSymmetric_of_diagonal_action e s R hRe
    have hR_nonneg : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (R v) v) :=
      re_inner_nonneg_of_diagonal_action e s hs_nonneg R hRe
    have hR_sq : R ∘ₗ R = T := by
      apply e.toBasis.ext
      intro i
      change R (R (e i)) = T (e i)
      rw [hRe i, map_smul, hRe i, smul_smul, hTe i]
      congr 1
      have h_sq : s i * s i = d i := Real.mul_self_sqrt (hd_nonneg i)
      exact_mod_cast h_sq
    exact ⟨R, ⟨hR_sym, hR_nonneg⟩, hR_sq⟩
  have hDE : condD → condE := by
    intro ⟨R, ⟨hR_sym, _⟩, hR_sq⟩
    exact ⟨R, hR_sym, hR_sq⟩
  have hEF : condE → condF := by
    intro ⟨R, hR_sym, hR_sq⟩
    refine ⟨R, ?_⟩
    rw [hR_sym.adjoint_eq]
    exact hR_sq
  have hFA : condF → condA := by
    intro ⟨R, hR_gram⟩
    have h_sym : T.IsSymmetric := by
      intro u v
      rw [← hR_gram]
      change inner 𝕜 (LinearMap.adjoint R (R u)) v = inner 𝕜 u (LinearMap.adjoint R (R v))
      rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    have h_nonneg : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v) := by
      intro v
      rw [← hR_gram]
      change 0 ≤ RCLike.re (inner 𝕜 (LinearMap.adjoint R (R v)) v)
      rw [LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        RCLike.ofReal_re]
      exact sq_nonneg ‖R v‖
    exact ⟨h_sym, h_nonneg⟩
  exact ⟨hAB, hBC, hCD, hDE, hEF, hFA⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the positive operator `T(x₁, x₂) = (4x₁, x₂)` on `EuclideanSpace ℝ (Fin 2)`
is non-zero and satisfies the positivity characterization (a).
-/
lemma equivalent_characterizations_of_positive_operators_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      T.IsSymmetric ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T v) v) := by
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![2 * v 0, v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  refine ⟨LinearMap.adjoint R ∘ₗ R, ?_, ?_, ?_⟩
  · intro h_zero
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h_eq : inner ℝ ((LinearMap.adjoint R ∘ₗ R) e0) e0 = 0 := by
      rw [h_zero, LinearMap.zero_apply, inner_zero_left]
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left] at h_eq
    have h_norm : ‖R e0‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact h_eq
    have h_re0_zero : R e0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm)
    have h_coord : (R e0) 0 = 2 := by
      simp [R, e0]
    have h_zero_coord : (R e0) 0 = 0 := by rw [h_re0_zero]; rfl
    linarith
  · intro u v
    change inner ℝ (LinearMap.adjoint R (R u)) v = inner ℝ u (LinearMap.adjoint R (R v))
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  · intro v
    change 0 ≤ RCLike.re (inner ℝ (LinearMap.adjoint R (R v)) v)
    rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact sq_nonneg ‖R v‖

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.equivalent_characterizations_of_positive_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_positive_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.equivalent_characterizations_of_positive_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_positive_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
