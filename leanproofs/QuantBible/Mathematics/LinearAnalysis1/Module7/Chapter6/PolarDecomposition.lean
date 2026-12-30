-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.UniquenessOfPositiveSquareRoot

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 6 (Consequences of SVD)
# Target: Theorem: Polar Decomposition
# Markdown Proof: [[Proof of Polar Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝔽` equipped with `[RCLike 𝔽]`, unifying `ℝ` and `ℂ`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝔽 V]`,
  and `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped InnerProductSpace
open QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a real eigenvalue of a positive operator is nonnegative.
-/
private lemma positive_eig_nonneg
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
    {R : V →ₗ[𝔽] V} (hR : R.IsPositive)
    {v : V} {μ : ℝ} (hv : v ≠ 0) (heig : R v = (μ : 𝔽) • v) :
    0 ≤ μ := by
  have h_pos : 0 ≤ RCLike.re (⟪R v, v⟫_𝔽) := hR.2 v
  rw [heig, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K] at h_pos
  have h_re : RCLike.re ((μ : 𝔽) * (‖v‖ : 𝔽) ^ 2) = μ * ‖v‖ ^ 2 := by
    rw [show (μ : 𝔽) * (‖v‖ : 𝔽) ^ 2 = ((μ * ‖v‖ ^ 2 : ℝ) : 𝔽) by push_cast; ring]
    exact RCLike.ofReal_re (μ * ‖v‖ ^ 2)
  rw [h_re] at h_pos
  have h_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  nlinarith

/--
Shows that the Gram operator `T* T` is a positive operator.
-/
private lemma gram_is_positive
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    (LinearMap.adjoint T ∘ₗ T).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro u v
    calc
      ⟪(LinearMap.adjoint T ∘ₗ T) u, v⟫_𝔽
          = ⟪LinearMap.adjoint T (T u), v⟫_𝔽 := rfl
      _ = ⟪T u, T v⟫_𝔽 := LinearMap.adjoint_inner_left T v (T u)
      _ = ⟪u, LinearMap.adjoint T (T v)⟫_𝔽 := (LinearMap.adjoint_inner_right T u (T v)).symm
      _ = ⟪u, (LinearMap.adjoint T ∘ₗ T) v⟫_𝔽 := rfl
  · intro v
    have h_eq : ⟪(LinearMap.adjoint T ∘ₗ T) v, v⟫_𝔽 = ⟪T v, T v⟫_𝔽 :=
      LinearMap.adjoint_inner_left T v (T v)
    rw [h_eq]
    exact inner_self_nonneg

/--
Shows that `ker (T* T) = ker T` for any linear operator on a finite-dimensional inner product space.
-/
private lemma ker_gram_eq_ker
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hv
    have h_self : ⟪T v, T v⟫_𝔽 = 0 := by
      calc
        ⟪T v, T v⟫_𝔽 = ⟪LinearMap.adjoint T (T v), v⟫_𝔽 :=
          (LinearMap.adjoint_inner_left T v (T v)).symm
        _ = ⟪(0 : V), v⟫_𝔽 := by rw [hv]
        _ = 0 := inner_zero_left v
    exact inner_self_eq_zero.mp h_self
  · intro hv
    rw [hv, map_zero]

/--
Constructs the positive square root of a positive operator via its spectral decomposition.
-/
private lemma exists_positive_sqrt
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {G : V →ₗ[𝔽] V} (hG : G.IsPositive) :
    ∃ P : V →ₗ[𝔽] V, P.IsPositive ∧ P * P = G := by
  let hn : Module.finrank 𝔽 V = Module.finrank 𝔽 V := rfl
  let e : OrthonormalBasis (Fin (Module.finrank 𝔽 V)) 𝔽 V := hG.1.eigenvectorBasis hn
  let μ : Fin (Module.finrank 𝔽 V) → ℝ := hG.1.eigenvalues hn
  let P : V →ₗ[𝔽] V :=
    { toFun := fun v => ∑ i, ((Real.sqrt (μ i) : 𝔽) * ⟪e i, v⟫_𝔽) • e i
      map_add' := fun u v => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring_nf }
  have hP_action : ∀ i, P (e i) = (Real.sqrt (μ i) : 𝔽) • e i := by
    intro i
    change ∑ j, ((Real.sqrt (μ j) : 𝔽) * ⟪e j, e i⟫_𝔽) • e j = (Real.sqrt (μ i) : 𝔽) • e i
    rw [Finset.sum_eq_single i]
    · simp [e.orthonormal.1 i]
    · intro j _ hji
      simp [e.orthonormal.2 hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hP_pos : P.IsPositive := by
    refine ⟨?_, ?_⟩
    · intro u v
      change ⟪∑ i, ((Real.sqrt (μ i) : 𝔽) * ⟪e i, u⟫_𝔽) • e i, v⟫_𝔽 =
        ⟪u, ∑ i, ((Real.sqrt (μ i) : 𝔽) * ⟪e i, v⟫_𝔽) • e i⟫_𝔽
      rw [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, inner_smul_right, map_mul, RCLike.conj_ofReal,
        inner_conj_symm]
      ring
    · intro v
      have h_eq : ⟪P v, v⟫_𝔽 = ∑ i, (Real.sqrt (μ i) : 𝔽) * ((‖⟪e i, v⟫_𝔽‖ : ℝ) : 𝔽) ^ 2 := by
        change ⟪∑ i, ((Real.sqrt (μ i) : 𝔽) * ⟪e i, v⟫_𝔽) • e i, v⟫_𝔽 = _
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_left, map_mul, RCLike.conj_ofReal, mul_assoc]
        rw [show starRingEnd 𝔽 ⟪e i, v⟫_𝔽 * ⟪e i, v⟫_𝔽 = ((‖⟪e i, v⟫_𝔽‖ : ℝ) : 𝔽) ^ 2 by
          rw [mul_comm, RCLike.mul_conj]]
      rw [h_eq, map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [show (Real.sqrt (μ i) : 𝔽) * ((‖⟪e i, v⟫_𝔽‖ : ℝ) : 𝔽) ^ 2 =
          ((Real.sqrt (μ i) * ‖⟪e i, v⟫_𝔽‖ ^ 2 : ℝ) : 𝔽) by push_cast; ring]
      rw [RCLike.ofReal_re]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hP_sq : P * P = G := by
    apply e.toBasis.ext
    intro i
    change P (P (e i)) = G (e i)
    rw [hP_action i, map_smul, hP_action i, smul_smul]
    have h_μi : 0 ≤ μ i :=
      positive_eig_nonneg hG (e.orthonormal.ne_zero i) (hG.1.apply_eigenvectorBasis hn i)
    rw [show (Real.sqrt (μ i) : 𝔽) * (Real.sqrt (μ i) : 𝔽) = (μ i : 𝔽) by
      norm_cast
      exact Real.mul_self_sqrt h_μi]
    exact (hG.1.apply_eigenvectorBasis hn i).symm
  exact ⟨P, hP_pos, hP_sq⟩

-- Zone 5: Primary Target Theorem
/--
Establishes the uniqueness of the positive factor in any polar decomposition `T = S₀ R`
where `S₀` is unitary (`S₀* S₀ = id`) and `R` is positive.
-/
theorem polar_decomposition_unique_positive
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T P R : V →ₗ[𝔽] V)
    (S₀ : V →ₗ[𝔽] V)
    (hP_pos : P.IsPositive) (hP_sq : P * P = LinearMap.adjoint T ∘ₗ T)
    (hR_pos : R.IsPositive)
    (hS₀_unitary : LinearMap.adjoint S₀ ∘ₗ S₀ = LinearMap.id)
    (h_eq : T = S₀ ∘ₗ R) :
    R = P := by
  have hR_adj : LinearMap.adjoint R = R := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right 𝔽
    intro y
    rw [LinearMap.adjoint_inner_left]
    exact (hR_pos.1 x y).symm
  have hR_sq : R * R = LinearMap.adjoint T ∘ₗ T := by
    calc
      R * R = R ∘ₗ R := rfl
      _ = R ∘ₗ (LinearMap.id ∘ₗ R) := rfl
      _ = R ∘ₗ ((LinearMap.adjoint S₀ ∘ₗ S₀) ∘ₗ R) := by rw [hS₀_unitary]
      _ = (R ∘ₗ LinearMap.adjoint S₀) ∘ₗ (S₀ ∘ₗ R) := by rfl
      _ = (LinearMap.adjoint R ∘ₗ LinearMap.adjoint S₀) ∘ₗ (S₀ ∘ₗ R) := by rw [hR_adj]
      _ = LinearMap.adjoint (S₀ ∘ₗ R) ∘ₗ (S₀ ∘ₗ R) := by rw [LinearMap.adjoint_comp]
      _ = LinearMap.adjoint T ∘ₗ T := by rw [← h_eq]
  exact uniqueness_of_positive_square_root (LinearMap.adjoint T ∘ₗ T) R P
    (gram_is_positive T) hR_pos hP_pos hR_sq hP_sq

/--
Establishes that when `T` is invertible, any two unitary operators `S₁, S₂` yielding
a right polar decomposition `T = Sᵢ P` must coincide.
-/
theorem polar_decomposition_unique_unitary_of_invertible
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T P S₁ S₂ : V →ₗ[𝔽] V)
    (hP_sq : P * P = LinearMap.adjoint T ∘ₗ T)
    (h_inj : Function.Injective T)
    (h₁ : T = S₁ ∘ₗ P)
    (h₂ : T = S₂ ∘ₗ P) :
    S₁ = S₂ := by
  have hP_inj : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun v hv => ?_
    have hv' : P v = 0 := hv
    have hG_v : (LinearMap.adjoint T ∘ₗ T) v = 0 := by
      calc
        (LinearMap.adjoint T ∘ₗ T) v = (P * P) v := by rw [← hP_sq]
        _ = P (P v) := rfl
        _ = P 0 := by rw [hv']
        _ = 0 := map_zero P
    have hv_ker : v ∈ LinearMap.ker T := by
      rw [← ker_gram_eq_ker T]
      exact hG_v
    exact (LinearMap.ker_eq_bot.mpr h_inj) ▸ hv_ker
  have hP_surj : Function.Surjective P :=
    LinearMap.injective_iff_surjective.mp hP_inj
  ext v
  rcases hP_surj v with ⟨u, rfl⟩
  have h_eq : (S₁ ∘ₗ P) u = (S₂ ∘ₗ P) u := by rw [← h₁, ← h₂]
  exact h_eq

/--
Establishes the existence of a positive square root `P` of `T* T` and a left polar
decomposition positive square root `Q` of `T T*` for every linear operator on a
finite-dimensional inner product space.
-/
theorem exists_polar_positive_factors
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    (∃ P : V →ₗ[𝔽] V, P.IsPositive ∧ P * P = LinearMap.adjoint T ∘ₗ T) ∧
    (∃ Q : V →ₗ[𝔽] V, Q.IsPositive ∧ Q * Q = T ∘ₗ LinearMap.adjoint T) := by
  refine ⟨exists_positive_sqrt (gram_is_positive T), ?_⟩
  have h_adj : LinearMap.adjoint (LinearMap.adjoint T) ∘ₗ LinearMap.adjoint T =
      T ∘ₗ LinearMap.adjoint T := by
    rw [LinearMap.adjoint_adjoint]
  rw [← h_adj]
  exact exists_positive_sqrt (gram_is_positive (LinearMap.adjoint T))

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `polar_decomposition_unique_positive` are jointly
satisfiable on `ℝ²` by the invertible non-normal operator `T(x₁, x₂) = (3x₂, -4x₁)`.
-/
lemma polar_decomposition_witness :
    ∃ (T P S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      P.IsPositive ∧
      P * P = LinearMap.adjoint T ∘ₗ T ∧
      LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧
      T = S ∘ₗ P ∧
      Function.Injective T := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![3 * x 1, -4 * x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![4 * x 0, 3 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, -x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨T, P, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hT
    have h0 := congr_fun (congr_arg WithLp.ofLp (LinearMap.congr_fun hT (WithLp.toLp 2 ![1, 0]))) 1
    simp [T] at h0
  · refine ⟨?_, ?_⟩
    · intro x y
      simp only [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · intro x
      simp only [P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_real]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    change ⟪P (P x), y⟫_ℝ = ⟪LinearMap.adjoint T (T x), y⟫_ℝ
    rw [LinearMap.adjoint_inner_left]
    simp only [T, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    change ⟪LinearMap.adjoint S (S x), y⟫_ℝ = ⟪x, y⟫_ℝ
    rw [LinearMap.adjoint_inner_left]
    simp only [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · ext x i
    fin_cases i <;> simp [T, P, S]
  · intro x y hxy
    ext i
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
    simp [T] at h0 h1
    fin_cases i
    · exact h1
    · exact h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.polar_decomposition_unique_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polar_decomposition_unique_positive

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.polar_decomposition_unique_unitary_of_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polar_decomposition_unique_unitary_of_invertible

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.exists_polar_positive_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_polar_positive_factors

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.polar_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polar_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
