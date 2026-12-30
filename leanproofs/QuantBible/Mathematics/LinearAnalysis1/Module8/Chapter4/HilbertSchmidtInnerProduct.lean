-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Trace

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 4
# Target: Theorem: Hilbert-Schmidt Inner Product and Trace Representation
# Markdown Proof: [[Proof of Hilbert-Schmidt Inner Product and Trace Representation]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 10 (Trace),
  doi:10.1007/978-3-031-41026-0
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is abstracted to any `[RCLike 𝔽]`, which covers both `ℝ` and `ℂ`.
  The vector space `V` carries `[NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
  [FiniteDimensional 𝔽 V]`. Additional Lean-only technical typeclasses: `[DecidableEq]` only
  where needed locally inside proofs or finite-index sums.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

open scoped InnerProductSpace BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
section Definitions

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]

/--
Defines the Hilbert-Schmidt inner product on linear endomorphisms of a
finite-dimensional inner product space as `tr(S T*)`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Chapter 10, doi:10.1007/978-3-031-41026-0.
-/
noncomputable def hilbertSchmidtInner (S T : V →ₗ[𝔽] V) : 𝔽 :=
  LinearMap.trace 𝔽 V (S.comp (LinearMap.adjoint T))

/--
Defines the Hilbert-Schmidt norm on linear endomorphisms as the nonnegative
square root of the real part of the self-pairing `⟨T, T⟩_HS`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Chapter 10, doi:10.1007/978-3-031-41026-0.
-/
noncomputable def hilbertSchmidtNorm (T : V →ₗ[𝔽] V) : ℝ :=
  Real.sqrt (RCLike.re (hilbertSchmidtInner T T))

/--
Verifies that the Hilbert-Schmidt inner product collapses to `tr(S)` when the
second argument is the identity operator.
-/
lemma hilbert_schmidt_inner_id_right (S : V →ₗ[𝔽] V) :
    hilbertSchmidtInner S LinearMap.id = LinearMap.trace 𝔽 V S := by
  simp [hilbertSchmidtInner]

end Definitions

-- Zone 4: Private Algebraic Helper Lemmas
-- No additional private helper lemmas are required; all intermediate steps are
-- exposed directly in the theorem proofs below.

-- Zone 5: Primary Target Theorems
section Part1

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]

omit [FiniteDimensional 𝔽 V] in
/--
Establishes that the operator trace equals the sum of diagonal inner products
in any finite orthonormal basis.
-/
theorem trace_eq_sum_inner
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝔽 V)
    (T : V →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 V T = ∑ k : ι, ⟪b k, T (b k)⟫_𝔽 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace 𝔽 b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]

/--
Establishes the orthonormal-basis formula for the Hilbert-Schmidt inner product:
`⟨S, T⟩_HS = ∑ k, ⟨T (b k), S (b k)⟩`.
-/
theorem hilbert_schmidt_inner_eq_sum_inner
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝔽 V)
    (S T : V →ₗ[𝔽] V) :
    hilbertSchmidtInner S T = ∑ k : ι, ⟪T (b k), S (b k)⟫_𝔽 := by
  calc
    hilbertSchmidtInner S T
        = LinearMap.trace 𝔽 V (S.comp (LinearMap.adjoint T)) := rfl
    _ = LinearMap.trace 𝔽 V ((LinearMap.adjoint T).comp S) :=
          LinearMap.trace_comp_comm' (LinearMap.adjoint T) S
    _ = ∑ k : ι, ⟪b k, ((LinearMap.adjoint T).comp S) (b k)⟫_𝔽 :=
          trace_eq_sum_inner b ((LinearMap.adjoint T).comp S)
    _ = ∑ k : ι, ⟪T (b k), S (b k)⟫_𝔽 := by
          congr 1
          ext k
          simpa using (LinearMap.adjoint_inner_right T (b k) (S (b k)))

/--
Establishes that the orthonormal-basis sum defining the Hilbert-Schmidt inner
product is invariant across all orthonormal bases of `V`.
-/
theorem hilbert_schmidt_inner_basis_invariant
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ 𝔽 V)
    (b₂ : OrthonormalBasis ι₂ 𝔽 V)
    (S T : V →ₗ[𝔽] V) :
    ∑ k : ι₁, ⟪T (b₁ k), S (b₁ k)⟫_𝔽 = ∑ k : ι₂, ⟪T (b₂ k), S (b₂ k)⟫_𝔽 := by
  rw [← hilbert_schmidt_inner_eq_sum_inner b₁ S T,
      ← hilbert_schmidt_inner_eq_sum_inner b₂ S T]

end Part1

section Part2

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]

/--
Establishes that the real part of the self-pairing `⟨T, T⟩_HS` equals the sum
of squared norms `∑ k, ‖T (b k)‖²` in any orthonormal basis.
-/
theorem hilbert_schmidt_inner_self_re_eq_sum_norm_sq
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝔽 V)
    (T : V →ₗ[𝔽] V) :
    RCLike.re (hilbertSchmidtInner T T) = ∑ k : ι, ‖T (b k)‖ ^ 2 := by
  rw [hilbert_schmidt_inner_eq_sum_inner b T T, map_sum]
  congr 1
  ext k
  exact inner_self_eq_norm_sq (𝕜 := 𝔽) (T (b k))

/--
Establishes nonnegativity of the real part of the self-pairing `⟨T, T⟩_HS`.
-/
theorem hilbert_schmidt_inner_self_nonneg (T : V →ₗ[𝔽] V) :
    0 ≤ RCLike.re (hilbertSchmidtInner T T) := by
  classical
  let b := stdOrthonormalBasis 𝔽 V
  rw [hilbert_schmidt_inner_self_re_eq_sum_norm_sq b T]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/--
Establishes definiteness of the Hilbert-Schmidt inner product: `⟨T, T⟩_HS = 0`
if and only if `T = 0`.
-/
theorem hilbert_schmidt_inner_self_eq_zero_iff (T : V →ₗ[𝔽] V) :
    hilbertSchmidtInner T T = 0 ↔ T = 0 := by
  classical
  constructor
  · intro h_zero
    let b := stdOrthonormalBasis 𝔽 V
    have h_sum_zero : ∑ k, ‖T (b k)‖ ^ 2 = 0 := by
      rw [← hilbert_schmidt_inner_self_re_eq_sum_norm_sq b T, h_zero, map_zero]
    have h_term_zero : ∀ k, ‖T (b k)‖ ^ 2 = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp
        h_sum_zero k (Finset.mem_univ k)
    have h_apply_zero : ∀ k, T (b k) = 0 := fun k => by
      have h_sq : ‖T (b k)‖ ^ 2 = 0 := h_term_zero k
      have h_norm : ‖T (b k)‖ = 0 := by nlinarith [norm_nonneg (T (b k))]
      exact norm_eq_zero.mp h_norm
    exact b.toBasis.ext fun k => by simpa using h_apply_zero k
  · intro hT
    rw [hT]
    simp [hilbertSchmidtInner]

/--
Establishes additivity in the first slot of the Hilbert-Schmidt inner product.
-/
theorem hilbert_schmidt_inner_add_left (S₁ S₂ T : V →ₗ[𝔽] V) :
    hilbertSchmidtInner (S₁ + S₂) T =
      hilbertSchmidtInner S₁ T + hilbertSchmidtInner S₂ T := by
  unfold hilbertSchmidtInner
  rw [LinearMap.add_comp, map_add]

/--
Establishes homogeneity in the first slot of the Hilbert-Schmidt inner product.
-/
theorem hilbert_schmidt_inner_smul_left (α : 𝔽) (S T : V →ₗ[𝔽] V) :
    hilbertSchmidtInner (α • S) T = α * hilbertSchmidtInner S T := by
  unfold hilbertSchmidtInner
  rw [LinearMap.smul_comp, map_smul, smul_eq_mul]

/--
Establishes conjugate symmetry of the Hilbert-Schmidt inner product.
-/
theorem hilbert_schmidt_inner_conj_symm (S T : V →ₗ[𝔽] V) :
    starRingEnd 𝔽 (hilbertSchmidtInner T S) = hilbertSchmidtInner S T := by
  classical
  let b := stdOrthonormalBasis 𝔽 V
  rw [hilbert_schmidt_inner_eq_sum_inner b T S,
      hilbert_schmidt_inner_eq_sum_inner b S T,
      map_sum]
  congr 1
  ext k
  exact inner_conj_symm (T (b k)) (S (b k))

end Part2

section Part3

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]

/--
Establishes that the squared Hilbert-Schmidt norm equals the real part of
`tr(T T*)`.
-/
theorem hilbert_schmidt_norm_sq_eq_trace_comp_adjoint (T : V →ₗ[𝔽] V) :
    hilbertSchmidtNorm T ^ 2 = RCLike.re (LinearMap.trace 𝔽 V (T.comp (LinearMap.adjoint T))) := by
  unfold hilbertSchmidtNorm hilbertSchmidtInner
  exact Real.sq_sqrt (hilbert_schmidt_inner_self_nonneg T)

/--
Establishes that the squared Hilbert-Schmidt norm equals the real part of
`tr(T* T)`.
-/
theorem hilbert_schmidt_norm_sq_eq_trace_adjoint_comp (T : V →ₗ[𝔽] V) :
    hilbertSchmidtNorm T ^ 2 = RCLike.re (LinearMap.trace 𝔽 V ((LinearMap.adjoint T).comp T)) := by
  rw [hilbert_schmidt_norm_sq_eq_trace_comp_adjoint,
      LinearMap.trace_comp_comm' T (LinearMap.adjoint T)]

/--
Establishes that the squared Hilbert-Schmidt norm equals `∑ k, ‖T (b k)‖²` in
any finite orthonormal basis.
-/
theorem hilbert_schmidt_norm_sq_eq_sum_norm_sq
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝔽 V)
    (T : V →ₗ[𝔽] V) :
    hilbertSchmidtNorm T ^ 2 = ∑ k : ι, ‖T (b k)‖ ^ 2 := by
  unfold hilbertSchmidtNorm
  rw [Real.sq_sqrt (hilbert_schmidt_inner_self_nonneg T),
      hilbert_schmidt_inner_self_re_eq_sum_norm_sq b T]

end Part3

section Part4

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]

/--
Establishes the Cauchy-Schwarz inequality for the Hilbert-Schmidt inner product:
`|tr(S T*)| ≤ ‖S‖_HS ‖T‖_HS`.
-/
theorem hilbert_schmidt_cauchy_schwarz (S T : V →ₗ[𝔽] V) :
    ‖hilbertSchmidtInner S T‖ ≤ hilbertSchmidtNorm S * hilbertSchmidtNorm T := by
  classical
  let b := stdOrthonormalBasis 𝔽 V
  calc
    ‖hilbertSchmidtInner S T‖
        = ‖∑ k, ⟪T (b k), S (b k)⟫_𝔽‖ := by
            rw [hilbert_schmidt_inner_eq_sum_inner b S T]
    _ ≤ ∑ k, ‖⟪T (b k), S (b k)⟫_𝔽‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖S (b k)‖ * ‖T (b k)‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [mul_comm]
            exact norm_inner_le_norm (T (b k)) (S (b k))
    _ ≤ Real.sqrt (∑ k, ‖S (b k)‖ ^ 2) * Real.sqrt (∑ k, ‖T (b k)‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = hilbertSchmidtNorm S * hilbertSchmidtNorm T := by
            rw [← hilbert_schmidt_inner_self_re_eq_sum_norm_sq b S,
                ← hilbert_schmidt_inner_self_re_eq_sum_norm_sq b T]
            rfl

/--
Establishes the trace upper bound `|tr(T)| ≤ √(dim V) ‖T‖_HS`.
-/
theorem hilbert_schmidt_trace_bound (T : V →ₗ[𝔽] V) :
    ‖LinearMap.trace 𝔽 V T‖ ≤
      Real.sqrt (Module.finrank 𝔽 V : ℝ) * hilbertSchmidtNorm T := by
  have h_id_norm : hilbertSchmidtNorm (LinearMap.id : V →ₗ[𝔽] V) =
      Real.sqrt (Module.finrank 𝔽 V : ℝ) := by
    unfold hilbertSchmidtNorm hilbertSchmidtInner
    simp [LinearMap.trace_id]
  calc
    ‖LinearMap.trace 𝔽 V T‖
        = ‖hilbertSchmidtInner T LinearMap.id‖ := by
            rw [hilbert_schmidt_inner_id_right]
    _ ≤ hilbertSchmidtNorm T * hilbertSchmidtNorm (LinearMap.id : V →ₗ[𝔽] V) :=
            hilbert_schmidt_cauchy_schwarz T LinearMap.id
    _ = Real.sqrt (Module.finrank 𝔽 V : ℝ) * hilbertSchmidtNorm T := by
            rw [h_id_norm, mul_comm]

/--
Establishes two-sided unitary invariance of the Hilbert-Schmidt norm:
`‖U T W‖_HS = ‖T‖_HS` for unitary operators `U` and `W`.
-/
theorem hilbert_schmidt_unitary_invariant
    (T U W : V →ₗ[𝔽] V)
    (hU : (LinearMap.adjoint U).comp U = LinearMap.id)
    (hW : W.comp (LinearMap.adjoint W) = LinearMap.id) :
    hilbertSchmidtNorm (U.comp (T.comp W)) = hilbertSchmidtNorm T := by
  have h_sq : hilbertSchmidtNorm (U.comp (T.comp W)) ^ 2 = hilbertSchmidtNorm T ^ 2 := by
    rw [hilbert_schmidt_norm_sq_eq_trace_comp_adjoint,
        hilbert_schmidt_norm_sq_eq_trace_comp_adjoint]
    congr 1
    calc
      LinearMap.trace 𝔽 V ((U.comp (T.comp W)).comp (LinearMap.adjoint (U.comp (T.comp W))))
          = LinearMap.trace 𝔽 V
              (U.comp (T.comp ((W.comp (LinearMap.adjoint W)).comp
                ((LinearMap.adjoint T).comp (LinearMap.adjoint U))))) := by
              rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp]
              simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace 𝔽 V
            (U.comp (T.comp ((LinearMap.adjoint T).comp (LinearMap.adjoint U)))) := by
              rw [hW, LinearMap.id_comp]
      _ = LinearMap.trace 𝔽 V
            ((LinearMap.adjoint U).comp (U.comp (T.comp (LinearMap.adjoint T)))) := by
              simpa [LinearMap.comp_assoc] using
                LinearMap.trace_comp_comm'
                  (LinearMap.adjoint U) (U.comp (T.comp (LinearMap.adjoint T)))
      _ = LinearMap.trace 𝔽 V
            (((LinearMap.adjoint U).comp U).comp (T.comp (LinearMap.adjoint T))) := by
              simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace 𝔽 V (T.comp (LinearMap.adjoint T)) := by
              rw [hU, LinearMap.id_comp]
  have h_nonneg_l : 0 ≤ hilbertSchmidtNorm (U.comp (T.comp W)) := Real.sqrt_nonneg _
  have h_nonneg_r : 0 ≤ hilbertSchmidtNorm T := Real.sqrt_nonneg _
  nlinarith

/--
Establishes the upper bound `‖T‖_HS ≤ √(dim V) ‖T‖_op` relating the
Hilbert-Schmidt norm and the operator norm.
-/
theorem hilbert_schmidt_le_sqrt_dim_mul_op_norm (T : V →L[𝔽] V) :
    hilbertSchmidtNorm T.toLinearMap ≤ Real.sqrt (Module.finrank 𝔽 V : ℝ) * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis 𝔽 V
  have h_sq : hilbertSchmidtNorm T.toLinearMap ^ 2 ≤
      (Module.finrank 𝔽 V : ℝ) * ‖T‖ ^ 2 := by
    rw [hilbert_schmidt_norm_sq_eq_sum_norm_sq b T.toLinearMap]
    calc
      ∑ k, ‖T (b k)‖ ^ 2
          ≤ ∑ k, (‖T‖ * ‖b k‖) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h_le : ‖T (b k)‖ ≤ ‖T‖ * ‖b k‖ := T.le_opNorm (b k)
              nlinarith [norm_nonneg (T (b k))]
      _ = ∑ _k : Fin (Module.finrank 𝔽 V), ‖T‖ ^ 2 := by
              congr 1
              ext k
              rw [b.orthonormal.1 k, mul_one]
      _ = (Module.finrank 𝔽 V : ℝ) * ‖T‖ ^ 2 := by
              simp
  have h_rhs_sq : (Real.sqrt (Module.finrank 𝔽 V : ℝ) * ‖T‖) ^ 2 =
      (Module.finrank 𝔽 V : ℝ) * ‖T‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_nonneg_l : 0 ≤ hilbertSchmidtNorm T.toLinearMap := Real.sqrt_nonneg _
  have h_nonneg_r : 0 ≤ Real.sqrt (Module.finrank 𝔽 V : ℝ) * ‖T‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

end Part4

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the Hilbert-Schmidt inner product framework admits an explicit
non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` with nonzero, distinct
operators `S` and `T` whose self-pairings are strictly positive.
-/
lemma hilbert_schmidt_witness :
    ∃ (S T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      S ≠ 0 ∧
      T ≠ 0 ∧
      S ≠ T ∧
      0 < RCLike.re (hilbertSchmidtInner S S) ∧
      0 < RCLike.re (hilbertSchmidtInner T T) := by
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.id
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • LinearMap.id
  have hS_ne : S ≠ 0 := by
    intro h
    have h0 : S (EuclideanSpace.single 0 (1 : ℂ)) = 0 := by simp [h]
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    simp [S] at this
  have hT_ne : T ≠ 0 := by
    intro h
    have h0 : T (EuclideanSpace.single 0 (1 : ℂ)) = 0 := by simp [h]
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    simp [T] at this
  have hST_ne : S ≠ T := by
    intro h
    have h0 : S (EuclideanSpace.single 0 (1 : ℂ)) = T (EuclideanSpace.single 0 (1 : ℂ)) := by
      rw [h]
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    simp [S, T] at this
  have hS_pos : 0 < RCLike.re (hilbertSchmidtInner S S) := by
    have h_re_eq : hilbertSchmidtInner S S = (2 : ℂ) := by
      simp [S, hilbertSchmidtInner, LinearMap.trace_id]
    rw [h_re_eq]
    norm_num
  have hT_pos : 0 < RCLike.re (hilbertSchmidtInner T T) := by
    have h_re_eq : hilbertSchmidtInner T T = (8 : ℂ) := by
      unfold hilbertSchmidtInner
      change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
        (((2 : ℂ) • LinearMap.id).comp (LinearMap.adjoint ((2 : ℂ) • LinearMap.id))) = (8 : ℂ)
      simp only [LinearMap.adjoint.map_smulₛₗ, LinearMap.adjoint_id, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, map_smul, LinearMap.trace_id,
        smul_eq_mul, map_ofNat]
      norm_num
    rw [h_re_eq]
    norm_num
  exact ⟨S, T, hS_ne, hT_ne, hST_ne, hS_pos, hT_pos⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_id_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_id_right

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.trace_eq_sum_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_eq_sum_inner

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_eq_sum_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_eq_sum_inner

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_basis_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_basis_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_self_re_eq_sum_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_self_re_eq_sum_norm_sq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_self_nonneg

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_self_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_self_eq_zero_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_add_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_add_left

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_smul_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_smul_left

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_inner_conj_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_inner_conj_symm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_norm_sq_eq_trace_comp_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_norm_sq_eq_trace_comp_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_norm_sq_eq_trace_adjoint_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_norm_sq_eq_trace_adjoint_comp

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_norm_sq_eq_sum_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_norm_sq_eq_sum_norm_sq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_cauchy_schwarz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_cauchy_schwarz

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_trace_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_trace_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_unitary_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_unitary_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_le_sqrt_dim_mul_op_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_le_sqrt_dim_mul_op_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.hilbert_schmidt_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
