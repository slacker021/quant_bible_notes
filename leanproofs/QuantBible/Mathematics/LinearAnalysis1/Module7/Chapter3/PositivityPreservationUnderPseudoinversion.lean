-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 3 (Positive Operators)
# Target: Proposition: Positivity Preservation under Pseudoinversion
# Markdown Proof: [[Proof of Positivity Preservation under Pseudoinversion.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  with the Moore-Penrose pseudoinverse characterized by its four defining identities
  (reflexive generalized inverse with symmetric range and domain projections).
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Characterizes a linear operator `S` as the Moore-Penrose pseudoinverse of `T`
on an inner product space via the four Penrose identities.

**Reference:** Roger Penrose, *A generalized inverse for matrices*,
Mathematical Proceedings of the Cambridge Philosophical Society, 1955, 51(3),
Theorem 1, DOI: `10.1017/S0305004100030401`.
-/
def IsMoorePenrosePseudoinverse
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T S : V →ₗ[𝕜] V) : Prop :=
  T.comp (S.comp T) = T ∧
  S.comp (T.comp S) = S ∧
  (T.comp S).IsSymmetric ∧
  (S.comp T).IsSymmetric

/--
Verifies that the identity operator is its own Moore-Penrose pseudoinverse.
-/
lemma is_moore_penrose_pseudoinverse_id
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] :
    IsMoorePenrosePseudoinverse (LinearMap.id : V →ₗ[𝕜] V) LinearMap.id := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x y
    rfl
  · intro x y
    rfl

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that for any symmetric operator `T` with Moore-Penrose pseudoinverse `S`,
the two orthogonal projections `T ∘ S` and `S ∘ T` coincide.
-/
private lemma comp_comm_of_isSymmetric_pseudoinverse
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T S : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric)
    (h_mp : IsMoorePenrosePseudoinverse T S) :
    T.comp S = S.comp T := by
  obtain ⟨h_tst, h_sts, h_ts_symm, h_st_symm⟩ := h_mp
  have h_tst_app : ∀ v : V, T (S (T v)) = T v := fun v => by
    simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[𝕜] V => f v) h_tst
  have h_sts_app : ∀ v : V, S (T (S v)) = S v := fun v => by
    simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[𝕜] V => f v) h_sts
  -- Milestone 1: Show `T v = 0 → T (S v) = 0`.
  have h_ker_ts : ∀ v : V, T v = 0 → T (S v) = 0 := by
    intro v h
    have h_id : inner 𝕜 (T (S v)) (T (S v)) = 0 := by
      calc
        inner 𝕜 (T (S v)) (T (S v))
            = inner 𝕜 (T (S (T (S v)))) v := (h_ts_symm (T (S v)) v).symm
        _ = inner 𝕜 (T (S v)) v := by rw [h_sts_app v]
        _ = inner 𝕜 (S v) (T v) := h_symm (S v) v
        _ = inner 𝕜 (S v) 0 := by rw [h]
        _ = 0 := inner_zero_right _
    exact inner_self_eq_zero.mp h_id
  -- Milestone 2: Show `T (S v) = 0 → T v = 0`.
  have h_ts_ker : ∀ v : V, T (S v) = 0 → T v = 0 := by
    intro v h
    apply ext_inner_right 𝕜
    intro y
    have h_id : inner 𝕜 (T (S v)) (T y) = inner 𝕜 v (T (S (T y))) := by
      calc
        inner 𝕜 (T (S v)) (T y)
            = inner 𝕜 ((T.comp S) v) (T y) := rfl
        _ = inner 𝕜 v ((T.comp S) (T y)) := h_ts_symm v (T y)
        _ = inner 𝕜 v (T (S (T y))) := rfl
    rw [h, inner_zero_left, h_tst_app y, ← h_symm v y] at h_id
    rw [inner_zero_left]
    exact h_id.symm
  -- Milestone 3: Deduce the two absorption identities.
  have h_abs1 : ∀ v : V, T (S (S (T v))) = T (S v) := by
    intro v
    have h_diff : T (v - S (T v)) = 0 := by rw [map_sub, h_tst_app v, sub_self]
    have h_zero : T (S (v - S (T v))) = 0 := h_ker_ts _ h_diff
    rw [map_sub, map_sub, sub_eq_zero] at h_zero
    exact h_zero.symm
  have h_abs2 : ∀ v : V, S (T (T (S v))) = S (T v) := by
    intro v
    have h_diff_ts : T (S (v - T (S v))) = 0 := by
      rw [map_sub, map_sub, h_sts_app v, sub_self]
    have h_diff_t : T (v - T (S v)) = 0 := h_ts_ker _ h_diff_ts
    have h_zero : S (T (v - T (S v))) = 0 := by rw [h_diff_t, map_zero]
    rw [map_sub, map_sub, sub_eq_zero] at h_zero
    exact h_zero.symm
  -- Milestone 4: Compare `T ∘ S` and `S ∘ T` via inner products.
  ext x
  apply ext_inner_right 𝕜
  intro y
  calc
    inner 𝕜 (T (S x)) y
        = inner 𝕜 (T (S (S (T x)))) y := by rw [h_abs1 x]
    _ = inner 𝕜 (S (T x)) (T (S y)) := h_ts_symm (S (T x)) y
    _ = inner 𝕜 x (S (T (T (S y)))) := h_st_symm x (T (S y))
    _ = inner 𝕜 x (S (T y)) := by rw [h_abs2 y]
    _ = inner 𝕜 (S (T x)) y := (h_st_symm x y).symm

/--
Establishes the forward direction: if `T` is a positive linear operator and `S`
is its Moore-Penrose pseudoinverse, then `S` is a positive linear operator.
-/
private lemma forward_positivity_preservation
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T S : V →ₗ[𝕜] V)
    (h_mp : IsMoorePenrosePseudoinverse T S)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) :
    S.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (S x) x) := by
  have h_comm : T.comp S = S.comp T :=
    comp_comm_of_isSymmetric_pseudoinverse T S h_symm h_mp
  obtain ⟨_, h_sts, h_ts_symm, _⟩ := h_mp
  have h_s_sts : ∀ x : V, S (T (S x)) = S x := fun x => by
    simpa [LinearMap.comp_apply] using congrArg (fun f : V →ₗ[𝕜] V => f x) h_sts
  have h_st_eq : ∀ x : V, S (T x) = T (S x) := fun x => by
    simpa [LinearMap.comp_apply] using (congrArg (fun f : V →ₗ[𝕜] V => f x) h_comm).symm
  constructor
  · -- Milestone 1: Prove `S` is symmetric.
    intro x y
    calc
      inner 𝕜 (S x) y
          = inner 𝕜 (S (T (S x))) y := by rw [h_s_sts]
      _ = inner 𝕜 (T (S (S x))) y := by rw [h_st_eq]
      _ = inner 𝕜 (S x) (T (S y)) := h_ts_symm (S x) y
      _ = inner 𝕜 (T (S x)) (S y) := (h_symm (S x) (S y)).symm
      _ = inner 𝕜 x (T (S (S y))) := h_ts_symm x (S y)
      _ = inner 𝕜 x (S (T (S y))) := by rw [h_st_eq]
      _ = inner 𝕜 x (S y) := by rw [h_s_sts]
  · -- Milestone 2: Prove `S` is positive semidefinite.
    intro x
    have h_eq : inner 𝕜 (S x) x = inner 𝕜 (T (S x)) (S x) := by
      calc
        inner 𝕜 (S x) x
            = inner 𝕜 (S (T (S x))) x := by rw [h_s_sts]
        _ = inner 𝕜 (T (S (S x))) x := by rw [h_st_eq]
        _ = inner 𝕜 (S x) (T (S x)) := h_ts_symm (S x) x
        _ = inner 𝕜 (T (S x)) (S x) := (h_symm (S x) (S x)).symm
    rw [h_eq]
    exact h_pos (S x)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that on an inner product space `V` over `ℝ` or `ℂ`, a linear
operator `T` is positive (self-adjoint and positive semidefinite) if and only if
its Moore-Penrose pseudoinverse `S` is positive.
-/
theorem positivity_preservation_under_pseudoinversion
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T S : V →ₗ[𝕜] V)
    (h_mp : IsMoorePenrosePseudoinverse T S) :
    (T.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ↔
    (S.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (S x) x)) := by
  let _ : FiniteDimensional 𝕜 V := inferInstance
  constructor
  · -- Forward direction: `T` positive implies `S` positive.
    rintro ⟨h_symm, h_pos⟩
    exact forward_positivity_preservation T S h_mp h_symm h_pos
  · -- Reverse direction: `S` positive implies `T` positive by symmetry of Penrose axioms.
    rintro ⟨h_symm_s, h_pos_s⟩
    have h_mp_sym : IsMoorePenrosePseudoinverse S T :=
      ⟨h_mp.2.1, h_mp.1, h_mp.2.2.2, h_mp.2.2.1⟩
    exact forward_positivity_preservation S T h_mp_sym h_symm_s h_pos_s

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `positivity_preservation_under_pseudoinversion`
are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)` by the non-zero,
non-invertible positive operator `(x₁, x₂) ↦ (2x₁, 0)` and its pseudoinverse
`(x₁, x₂) ↦ (x₁ / 2, 0)`.
-/
lemma positivity_preservation_under_pseudoinversion_witness :
    ∃ (T S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsMoorePenrosePseudoinverse T S ∧
      (T.IsSymmetric ∧ ∀ x, 0 ≤ RCLike.re (inner ℝ (T x) x)) ∧
      T ≠ 0 ∧
      T ≠ S := by
  let mkOp : ℝ → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := fun c =>
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then c * x i else 0)
      map_add' := fun x y => by
        ext i
        by_cases h : i = 0 <;> simp [h, mul_add]
      map_smul' := fun r x => by
        ext i
        by_cases h : i = 0 <;> simp [h, mul_left_comm] }
  refine ⟨mkOp 2, mkOp (1 / 2), ?_, ?_, ?_, ?_⟩
  · -- Verify the four Moore-Penrose identities.
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x i; by_cases h : i = 0 <;> simp [mkOp, h]
    · ext x i; by_cases h : i = 0 <;> simp [mkOp, h]
    · intro x y
      simp only [LinearMap.comp_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, star_trivial, mkOp, LinearMap.coe_mk, AddHom.coe_mk]
      norm_num
      ring
    · intro x y
      simp only [LinearMap.comp_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, star_trivial, mkOp, LinearMap.coe_mk, AddHom.coe_mk]
      norm_num
      ring
  · -- Verify `T` is symmetric and positive semidefinite.
    constructor
    · intro x y
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, mkOp, LinearMap.coe_mk, AddHom.coe_mk]
      norm_num
      ring
    · intro x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, mkOp, LinearMap.coe_mk, AddHom.coe_mk, RCLike.re_to_real]
      norm_num
      nlinarith [sq_nonneg (x 0)]
  · -- Non-degeneracy: `T ≠ 0`.
    intro h_eq
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h_val := congrArg (fun f => (f e0) 0) h_eq
    simp [mkOp, e0] at h_val
  · -- Non-degeneracy: `T ≠ S`.
    intro h_eq
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h_val := congrArg (fun f => (f e0) 0) h_eq
    simp [mkOp, e0] at h_val
    norm_num at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.is_moore_penrose_pseudoinverse_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms is_moore_penrose_pseudoinverse_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positivity_preservation_under_pseudoinversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positivity_preservation_under_pseudoinversion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positivity_preservation_under_pseudoinversion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positivity_preservation_under_pseudoinversion_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
