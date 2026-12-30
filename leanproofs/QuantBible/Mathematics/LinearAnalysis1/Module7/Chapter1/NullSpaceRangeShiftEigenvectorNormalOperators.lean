-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 1: Self-Adjoint and Normal Operators
# Target: Proposition: Null Space, Range, Shift, and Eigenvector Properties
  of Normal Operators
# Markdown Proof:
  [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  7.20–7.23 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace
open LinearMap Submodule

section NormalOperatorProperties

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the norm equality `‖T v‖ = ‖T† v‖` for a normal operator `T` on a
finite-dimensional inner product space.
-/
private lemma normal_norm_eq_adjoint_norm
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T)
    (v : V) :
    ‖T v‖ = ‖adjoint T v‖ := by
  have h_sq : ‖T v‖ ^ 2 = ‖adjoint T v‖ ^ 2 := by
    have h1 : (‖T v‖ ^ 2 : 𝕜) = ⟪T v, T v⟫_𝕜 := by
      simp [inner_self_eq_norm_sq_to_K]
    have h2 : (‖adjoint T v‖ ^ 2 : 𝕜) = ⟪adjoint T v, adjoint T v⟫_𝕜 := by
      simp [inner_self_eq_norm_sq_to_K]
    have h_inner : ⟪T v, T v⟫_𝕜 = ⟪adjoint T v, adjoint T v⟫_𝕜 := by
      calc
        ⟪T v, T v⟫_𝕜 = ⟪adjoint T (T v), v⟫_𝕜 := (adjoint_inner_left T v (T v)).symm
        _ = ⟪(adjoint T * T) v, v⟫_𝕜 := rfl
        _ = ⟪(T * adjoint T) v, v⟫_𝕜 := by rw [h_normal]
        _ = ⟪T (adjoint T v), v⟫_𝕜 := rfl
        _ = ⟪adjoint T v, adjoint T v⟫_𝕜 := (adjoint_inner_right T (adjoint T v) v).symm
    have h_cast : ((‖T v‖ ^ 2 : ℝ) : 𝕜) = ((‖adjoint T v‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast
      rw [h1, h2, h_inner]
    exact RCLike.ofReal_injective h_cast
  have h_nonneg_left : 0 ≤ ‖T v‖ := norm_nonneg (T v)
  have h_nonneg_right : 0 ≤ ‖adjoint T v‖ := norm_nonneg (adjoint T v)
  nlinarith

-- Zone 5: Primary Target Theorem
/--
Establishes the equality of null spaces `ker T = ker T†` for a normal operator
`T` on a finite-dimensional inner product space.
-/
theorem normal_ker_eq_adjoint_ker
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T) :
    ker T = ker (adjoint T) := by
  ext v
  have h_norm : ‖T v‖ = ‖adjoint T v‖ := normal_norm_eq_adjoint_norm T h_normal v
  calc
    v ∈ ker T ↔ T v = 0 := mem_ker
    _ ↔ ‖T v‖ = 0 := norm_eq_zero.symm
    _ ↔ ‖adjoint T v‖ = 0 := by rw [h_norm]
    _ ↔ adjoint T v = 0 := norm_eq_zero
    _ ↔ v ∈ ker (adjoint T) := mem_ker.symm

/--
Establishes the orthogonal complement relation `range T = (ker T†)ᗮ` on a
finite-dimensional inner product space.
-/
private lemma range_eq_orthogonal_ker_adjoint_local (T : V →ₗ[𝕜] V) :
    range T = (ker (adjoint T))ᗮ := by
  have h_orth : (range T)ᗮ = ker (adjoint T) := by
    ext v
    rw [mem_orthogonal, mem_ker]
    constructor
    · intro h
      have h_self : ⟪adjoint T v, adjoint T v⟫_𝕜 = 0 := by
        calc
          ⟪adjoint T v, adjoint T v⟫_𝕜 = ⟪T (adjoint T v), v⟫_𝕜 :=
            adjoint_inner_right T (adjoint T v) v
          _ = 0 := h (T (adjoint T v)) ⟨adjoint T v, rfl⟩
      exact inner_self_eq_zero.mp h_self
    · intro hv u hu
      rcases hu with ⟨w, rfl⟩
      calc
        ⟪T w, v⟫_𝕜 = ⟪w, adjoint T v⟫_𝕜 := (adjoint_inner_right T w v).symm
        _ = ⟪w, 0⟫_𝕜 := by rw [hv]
        _ = 0 := inner_zero_right w
  calc
    range T = ((range T)ᗮ)ᗮ := (Submodule.orthogonal_orthogonal (range T)).symm
    _ = (ker (adjoint T))ᗮ := by rw [h_orth]

/--
Establishes the equality of ranges `range T = range T†` for a normal operator
`T` on a finite-dimensional inner product space.
-/
theorem normal_range_eq_adjoint_range
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T) :
    range T = range (adjoint T) := by
  have h_ker : ker T = ker (adjoint T) := normal_ker_eq_adjoint_ker T h_normal
  have h_range_left : range T = (ker (adjoint T))ᗮ :=
    range_eq_orthogonal_ker_adjoint_local T
  have h_range_right : range (adjoint T) = (ker T)ᗮ := by
    simpa [adjoint_adjoint] using (range_eq_orthogonal_ker_adjoint_local (adjoint T))
  calc
    range T = (ker (adjoint T))ᗮ := h_range_left
    _ = (ker T)ᗮ := by rw [h_ker]
    _ = range (adjoint T) := h_range_right.symm

/--
Establishes the orthogonal direct-sum decomposition `V = ker T ⊕ range T` for
a normal operator `T` on a finite-dimensional inner product space.
-/
theorem normal_isCompl_ker_range
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T) :
    IsCompl (ker T) (range T) := by
  have h_range : range T = range (adjoint T) := normal_range_eq_adjoint_range T h_normal
  have h_range_adj : range (adjoint T) = (ker T)ᗮ := by
    simpa [adjoint_adjoint] using (range_eq_orthogonal_ker_adjoint_local (adjoint T))
  rw [h_range, h_range_adj]
  exact Submodule.isCompl_orthogonal (ker T)

/--
Establishes that every spectral shift `T - λ • id` of a normal operator `T`
is normal.
-/
theorem normal_shift_is_normal
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T)
    (μ : 𝕜) :
    (T - μ • LinearMap.id) * adjoint (T - μ • LinearMap.id) =
      adjoint (T - μ • LinearMap.id) * (T - μ • LinearMap.id) := by
  have h_adj : adjoint (T - μ • LinearMap.id) = adjoint T - star μ • LinearMap.id := by
    simp [map_sub, map_smulₛₗ, adjoint_id]
  rw [h_adj]
  ext v
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, smul_sub, smul_smul]
  have h_comm : T (adjoint T v) = adjoint T (T v) := by
    simpa [mul_apply_eq_comp] using congrArg (fun f : V →ₗ[𝕜] V => f v) h_normal
  rw [h_comm, mul_comm μ (star μ)]
  abel

/--
Establishes that a normal operator `T` and its adjoint `T†` share the same
eigenvectors with conjugate eigenvalues.
-/
theorem normal_eigenvector_iff_adjoint_eigenvector
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T)
    (v : V)
    (μ : 𝕜) :
    T v = μ • v ↔ adjoint T v = star μ • v := by
  have h_shift_normal := normal_shift_is_normal T h_normal μ
  have h_ker := normal_ker_eq_adjoint_ker (T - μ • LinearMap.id) h_shift_normal
  have h_adj : adjoint (T - μ • LinearMap.id) = adjoint T - star μ • LinearMap.id := by
    simp [map_sub, map_smulₛₗ, adjoint_id]
  have h_mem : v ∈ ker (T - μ • LinearMap.id) ↔ v ∈ ker (adjoint T - star μ • LinearMap.id) := by
    rw [h_ker, h_adj]
  simpa [mem_ker, sub_eq_zero] using h_mem

/--
Establishes that for a normal operator `T` on a finite-dimensional inner
product space, `ker (T ^ k) = ker T` for every integer `k ≥ 1`.
-/
theorem normal_ker_pow_eq_ker
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T)
    (k : ℕ)
    (hk : 1 ≤ k) :
    ker (T ^ k) = ker T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have h_compl : IsCompl (ker T) (range T) := normal_isCompl_ker_range T h_normal
    ext v
    constructor
    · intro hv
      rw [mem_ker] at hv
      have h_step : (T ^ (m + 1)) (T v) = 0 := by
        simpa [pow_succ, mul_apply_eq_comp] using hv
      have h_in_ker_pow : T v ∈ ker (T ^ (m + 1)) := mem_ker.mpr h_step
      have h_in_ker : T v ∈ ker T := by
        simpa [ih] using h_in_ker_pow
      have h_in_range : T v ∈ range T := ⟨v, rfl⟩
      have h_zero : T v = 0 := by
        have h_inf : T v ∈ ker T ⊓ range T := ⟨h_in_ker, h_in_range⟩
        rw [h_compl.inf_eq_bot] at h_inf
        simpa using h_inf
      exact mem_ker.mpr h_zero
    · intro hv
      rw [mem_ker] at hv ⊢
      simp [pow_succ, mul_apply_eq_comp, hv]

/--
Establishes that for a normal operator `T` on a finite-dimensional inner
product space, `range (T ^ k) = range T` for every integer `k ≥ 1`.
-/
theorem normal_range_pow_eq_range
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T)
    (k : ℕ)
    (hk : 1 ≤ k) :
    range (T ^ k) = range T := by
  have h_le : range (T ^ k) ≤ range T := by
    intro w hw
    rcases hw with ⟨v, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm]
    refine ⟨(T ^ m) v, ?_⟩
    simp [pow_succ', mul_apply_eq_comp]
  have h_ker : ker (T ^ k) = ker T := normal_ker_pow_eq_ker T h_normal k hk
  have h_rn_pow := LinearMap.finrank_range_add_finrank_ker (T ^ k)
  have h_rn := LinearMap.finrank_range_add_finrank_ker T
  have h_finrank : Module.finrank 𝕜 (range (T ^ k)) = Module.finrank 𝕜 (range T) := by
    rw [h_ker] at h_rn_pow
    omega
  exact Submodule.eq_of_le_of_finrank_eq h_le h_finrank

end NormalOperatorProperties

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of the normal-operator theorems are jointly
satisfiable by the non-zero rotation operator `T(x₁, x₂, x₃) = (-x₂, x₁, 0)`
on `ℝ³`.
-/
lemma normal_operator_properties_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      T * adjoint T = adjoint T * T ∧
      T ≠ 0 ∧
      ∃ v ∈ ker T, v ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  let S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, -(x 0), 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  have h_adj : S = adjoint T := by
    apply (LinearMap.eq_adjoint_iff S T).mpr
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_three, T, S, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [← h_adj]
    ext x i
    fin_cases i <;> simp [T, S]
  · intro h_zero
    have h_val := congrArg (fun f => (f (WithLp.toLp 2 ![1, 0, 0])) 1) h_zero
    simp [T] at h_val
  · refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_, ?_⟩
    · rw [mem_ker]
      ext i
      fin_cases i <;> simp [T]
    · intro h_eq
      have h_val := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h_eq
      simp at h_val

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_ker_eq_adjoint_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_ker_eq_adjoint_ker

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_range_eq_adjoint_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_range_eq_adjoint_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_isCompl_ker_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_isCompl_ker_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_shift_is_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_shift_is_normal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_eigenvector_iff_adjoint_eigenvector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_eigenvector_iff_adjoint_eigenvector

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_ker_pow_eq_ker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_ker_pow_eq_ker

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_range_pow_eq_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_range_pow_eq_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_operator_properties_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_operator_properties_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
