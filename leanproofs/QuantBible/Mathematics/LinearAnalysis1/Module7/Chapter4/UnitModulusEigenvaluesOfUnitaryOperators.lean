-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization
# Target: Proposition: Unit-Modulus Eigenvalues of Unitary Operators
# Markdown Proof: [[Proof of Unit-Modulus Eigenvalues of Unitary Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]` captures `𝔽 ∈ {ℝ, ℂ}`,
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝔽 V]`, and `[FiniteDimensional 𝔽 V]`
  encode the finite-dimensional inner product space structure on `V`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open scoped ComplexInnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives norm preservation from the left-unitary condition `S* S = id`.
-/
private lemma norm_map_of_adjoint_comp_self
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (S : V →ₗ[𝔽] V)
    (h_left : LinearMap.adjoint S ∘ₗ S = LinearMap.id)
    (v : V) :
    ‖S v‖ = ‖v‖ := by
  have h_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h_inner : @inner 𝔽 V _ (S v) (S v) = @inner 𝔽 V _ v v := by
      calc
        @inner 𝔽 V _ (S v) (S v)
            = @inner 𝔽 V _ ((LinearMap.adjoint S) (S v)) v := by
              exact (LinearMap.adjoint_inner_left S v (S v)).symm
        _ = @inner 𝔽 V _ ((LinearMap.adjoint S ∘ₗ S) v) v := rfl
        _ = @inner 𝔽 V _ v v := by rw [h_left]; rfl
    have h_re := congrArg RCLike.re h_inner
    simpa [inner_self_eq_norm_sq] using h_re
  nlinarith [norm_nonneg (S v), norm_nonneg v]

-- Zone 5: Primary Target Theorem
/--
Establishes that every eigenvalue of a unitary operator on a finite-dimensional
inner product space over `ℝ` or `ℂ` has unit modulus.
-/
theorem unit_modulus_eigenvalues_of_unitary
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (S : V →ₗ[𝔽] V)
    (lam : 𝔽)
    (h_unitary_left : LinearMap.adjoint S ∘ₗ S = LinearMap.id)
    (h_unitary_right : S ∘ₗ LinearMap.adjoint S = LinearMap.id)
    (h_eig : ∃ v : V, v ≠ 0 ∧ S v = lam • v) :
    ‖lam‖ = 1 := by
  have _ := h_unitary_right
  -- Milestone 1: Extract a nonzero eigenvector `v` satisfying `S v = lam • v`.
  rcases h_eig with ⟨v, hv_ne, hv_eq⟩
  -- Milestone 2: Definiteness of the inner product implies `‖v‖ > 0`.
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  -- Milestone 3: Unitarity implies norm preservation `‖S v‖ = ‖v‖`.
  have h_isom : ‖S v‖ = ‖v‖ := norm_map_of_adjoint_comp_self S h_unitary_left v
  -- Milestone 4: Homogeneity of the norm yields `‖lam‖ * ‖v‖ = ‖v‖`.
  have h_mul : ‖lam‖ * ‖v‖ = ‖v‖ := by
    calc
      ‖lam‖ * ‖v‖ = ‖lam • v‖ := (norm_smul lam v).symm
      _ = ‖S v‖ := by rw [← hv_eq]
      _ = ‖v‖ := h_isom
  -- Milestone 5: Cancel `‖v‖ > 0` to conclude `‖lam‖ = 1`.
  have h_sub : (‖lam‖ - 1) * ‖v‖ = 0 := by linarith
  have h_zero : ‖lam‖ - 1 = 0 := by
    exact (mul_eq_zero.mp h_sub).resolve_right (ne_of_gt hv_pos)
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `unit_modulus_eigenvalues_of_unitary` are jointly
satisfiable on `ℂ²` via `S(z₀, z₁) = (i z₀, -z₁)` with eigenvalue `λ = i`.
-/
lemma unit_modulus_eigenvalues_of_unitary_witness :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (lam : ℂ),
      LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧
      S ∘ₗ LinearMap.adjoint S = LinearMap.id ∧
      (∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ S v = lam • v) ∧
      ‖lam‖ = 1 := by
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 fun j =>
        if j = 0 then Complex.I * z 0 else -z 1
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp [mul_add, add_comm]
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp [mul_left_comm] }
  let S_adj : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 fun j =>
        if j = 0 then -Complex.I * z 0 else -z 1
      map_add' := fun x y => by
        ext j
        fin_cases j <;> simp [mul_add, add_comm]
      map_smul' := fun c x => by
        ext j
        fin_cases j <;> simp [mul_left_comm] }
  have h_adj : LinearMap.adjoint S = S_adj := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.adjoint_inner_left]
    simp [S, S_adj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have h_left : LinearMap.adjoint S ∘ₗ S = LinearMap.id := by
    rw [h_adj]
    ext z j
    fin_cases j <;> simp [S, S_adj] <;> ring_nf <;> simp [Complex.I_sq]
  have h_right : S ∘ₗ LinearMap.adjoint S = LinearMap.id := by
    rw [h_adj]
    ext z j
    fin_cases j <;> simp [S, S_adj] <;> ring_nf <;> simp [Complex.I_sq]
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hv_ne : v ≠ 0 := by
    intro hv
    have h0 : v 0 = 0 := by rw [hv]; rfl
    simp [v] at h0
  have hv_eq : S v = Complex.I • v := by
    ext j
    fin_cases j <;> simp [S, v]
  exact ⟨S, Complex.I, h_left, h_right, ⟨v, hv_ne, hv_eq⟩, Complex.norm_I⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.unit_modulus_eigenvalues_of_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_modulus_eigenvalues_of_unitary

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.unit_modulus_eigenvalues_of_unitary_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_modulus_eigenvalues_of_unitary_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
