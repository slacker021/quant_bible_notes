-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal Operators
# Markdown Proof: [[Proof of Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal
  Operators.md]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.22
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
  Note on inner product convention: Mathlib defines `inner 𝕜 x y` to be conjugate-linear in
  the first argument and linear in the second, which swaps the conjugation in the intermediate
  scalar factor `(star α - star β) * inner 𝕜 u v = 0` while preserving the orthogonality
  conclusion `inner 𝕜 u v = 0`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open LinearMap

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that for any normal operator `T` on a finite-dimensional inner product space,
if `T v = β • v` then `adjoint T v = star β • v`.
-/
private lemma normal_adjoint_eigenvector
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_normal : T ∘ₗ adjoint T = adjoint T ∘ₗ T)
    (β : 𝕜)
    (v : V)
    (h_eig : T v = β • v) :
    adjoint T v = star β • v := by
  let S : V →ₗ[𝕜] V := T - β • LinearMap.id
  have h_adj_S : adjoint S = adjoint T - star β • LinearMap.id := by
    simp only [S, map_sub, map_smulₛₗ, adjoint_id]
    rfl
  have h_S_normal : S ∘ₗ adjoint S = adjoint S ∘ₗ S := by
    ext x
    have h_comm : T (adjoint T x) = adjoint T (T x) := by
      have := LinearMap.congr_fun h_normal x
      simpa using this
    simp only [S, h_adj_S, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, h_comm]
    module
  have h_norm_sq : inner 𝕜 (adjoint S v) (adjoint S v) = inner 𝕜 (S v) (S v) := by
    calc
      inner 𝕜 (adjoint S v) (adjoint S v)
          = inner 𝕜 (S (adjoint S v)) v := by
            rw [← adjoint_inner_left, adjoint_adjoint]
      _ = inner 𝕜 (adjoint S (S v)) v := by
            have := LinearMap.congr_fun h_S_normal v
            simpa using congrArg (fun w => inner 𝕜 w v) this
      _ = inner 𝕜 (S v) (S v) := by
            rw [adjoint_inner_left]
  have h_Sv : S v = 0 := by
    simp [S, h_eig]
  have h_inner_zero : inner 𝕜 (adjoint S v) (adjoint S v) = (0 : 𝕜) := by
    rw [h_norm_sq, h_Sv, inner_zero_left]
  have h_adj_Sv : adjoint S v = 0 := inner_self_eq_zero.mp h_inner_zero
  rw [h_adj_S] at h_adj_Sv
  exact sub_eq_zero.mp (by simpa using h_adj_Sv)

-- Zone 5: Primary Target Theorem
/--
Proves that eigenvectors corresponding to distinct eigenvalues of a normal operator on a
finite-dimensional inner product space are orthogonal.
-/
theorem eigenvectors_orthogonal_of_normal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_normal : T ∘ₗ adjoint T = adjoint T ∘ₗ T)
    (α β : 𝕜)
    (h_distinct : α ≠ β)
    (u v : V)
    (hu_ne : u ≠ 0)
    (hv_ne : v ≠ 0)
    (hu_eig : T u = α • u)
    (hv_eig : T v = β • v) :
    inner 𝕜 u v = 0 := by
  have _ := And.intro hu_ne hv_ne
  -- Milestone 1: Apply the adjoint eigenvector property of normal operators to `v`.
  have h_adj_eig : adjoint T v = star β • v :=
    normal_adjoint_eigenvector T h_normal β v hv_eig
  -- Milestone 2: Show `(star α - star β) * inner 𝕜 u v = 0` via the defining property of `adjoint`.
  have h_prod_zero : (star α - star β) * inner 𝕜 u v = 0 := by
    calc
      (star α - star β) * inner 𝕜 u v
          = star α * inner 𝕜 u v - star β * inner 𝕜 u v := by ring
      _ = inner 𝕜 (α • u) v - inner 𝕜 u (star β • v) := by
            rw [inner_smul_left, inner_smul_right]
            rfl
      _ = inner 𝕜 (T u) v - inner 𝕜 u (adjoint T v) := by
            rw [hu_eig, h_adj_eig]
      _ = inner 𝕜 (T u) v - inner 𝕜 (T u) v := by
            rw [adjoint_inner_right]
      _ = 0 := sub_self _
  -- Milestone 3: Cancel the nonzero scalar factor `star α - star β`.
  have h_scalar_ne : star α - star β ≠ 0 := by
    intro h_eq
    have h_star_eq : star α = star β := sub_eq_zero.mp h_eq
    exact h_distinct (star_injective h_star_eq)
  exact (mul_eq_zero.mp h_prod_zero).resolve_left h_scalar_ne

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `eigenvectors_orthogonal_of_normal` are jointly satisfiable
on `EuclideanSpace ℝ (Fin 2)` using the diagonal operator `T(x₁, x₂) = (x₁, 2 x₂)` with
distinct eigenvalues `1` and `2` and eigenvectors `(1, 0)` and `(0, 1)`.
-/
lemma eigenvectors_orthogonal_of_normal_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (α β : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      T ∘ₗ adjoint T = adjoint T ∘ₗ T ∧
      α ≠ β ∧
      u ≠ 0 ∧
      v ≠ 0 ∧
      T u = α • u ∧
      T v = β • v := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun i => if i = 0 then x 0 else 2 * x 1)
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
  have h_sa : adjoint T = T := by
    symm
    apply (eq_adjoint_iff T T).mpr
    intro x y
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T]
    ring
  refine ⟨T, 1, 2, e0, e1, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [h_sa]
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [e0] at this
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
    simp [e1] at this
  · ext i
    fin_cases i <;> simp [T, e0]
  · ext i
    fin_cases i <;> simp [T, e1]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.eigenvectors_orthogonal_of_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvectors_orthogonal_of_normal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.eigenvectors_orthogonal_of_normal_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvectors_orthogonal_of_normal_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
