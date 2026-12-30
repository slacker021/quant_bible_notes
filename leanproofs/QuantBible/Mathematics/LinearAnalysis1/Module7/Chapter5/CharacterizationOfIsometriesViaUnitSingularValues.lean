-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 5 (Singular Value Decomposition)
# Target: Theorem: Characterization of Isometries via Unit Singular Values
# Markdown Proof: [[Proof of Characterization of Isometries via Unit Singular Values]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7, Sec. 7F
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is unified as `[RCLike 𝕜]` covering both `ℝ` and `ℂ`.
  Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorem
/--
Characterizes linear isometries between finite-dimensional inner product spaces
over `ℝ` or `ℂ` as those linear maps whose singular values (the nonnegative
square roots of the eigenvalues of the Gram operator `S* S`) are all equal to `1`.
-/
theorem characterization_of_isometries_via_unit_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (S : V →ₗ[𝕜] W)
    {n : ℕ}
    (hn : Module.finrank 𝕜 V = n) :
    (∀ v : V, ‖S v‖ = ‖v‖) ↔
      ∀ i : Fin n,
        Real.sqrt
          ((LinearMap.isSymmetric_adjoint_comp_self S).eigenvalues hn i) = 1 := by
  let h_symm : (LinearMap.adjoint S ∘ₗ S).IsSymmetric :=
    LinearMap.isSymmetric_adjoint_comp_self S
  let b : OrthonormalBasis (Fin n) 𝕜 V := h_symm.eigenvectorBasis hn
  -- Milestone 1: Every eigenvalue of the Gram operator `S* S` is nonnegative.
  have h_eig_nonneg : ∀ i : Fin n, 0 ≤ h_symm.eigenvalues hn i := by
    intro i
    have h_apply : (LinearMap.adjoint S ∘ₗ S) (b i) = (h_symm.eigenvalues hn i : 𝕜) • b i :=
      h_symm.apply_eigenvectorBasis hn i
    have h_inner_eq :
        ⟪(LinearMap.adjoint S ∘ₗ S) (b i), b i⟫_𝕜 = (h_symm.eigenvalues hn i : 𝕜) := by
      rw [h_apply, inner_smul_left]
      have h_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [inner_self_eq_norm_sq_to_K, h_norm]
      simp
    have h_adj :
        ⟪(LinearMap.adjoint S ∘ₗ S) (b i), b i⟫_𝕜 = ⟪S (b i), S (b i)⟫_𝕜 := by
      simpa [LinearMap.comp_apply] using LinearMap.adjoint_inner_left S (b i) (S (b i))
    have h_re : RCLike.re ⟪S (b i), S (b i)⟫_𝕜 = h_symm.eigenvalues hn i := by
      have h_eq : ⟪S (b i), S (b i)⟫_𝕜 = (h_symm.eigenvalues hn i : 𝕜) :=
        h_adj.symm.trans h_inner_eq
      simpa using congrArg RCLike.re h_eq
    rw [← h_re]
    exact inner_self_nonneg
  -- Milestone 2: `S` is an isometry if and only if `S* S = id`.
  have h_iso_iff_gram :
      (∀ v : V, ‖S v‖ = ‖v‖) ↔ LinearMap.adjoint S ∘ₗ S = LinearMap.id := by
    constructor
    · intro h_iso
      have h_inner_pres : ∀ u v : V, ⟪S u, S v⟫_𝕜 = ⟪u, v⟫_𝕜 := by
        intro u v
        exact (LinearMap.norm_map_iff_inner_map_map S).mp h_iso u v
      apply LinearMap.ext
      intro u
      apply ext_inner_right 𝕜
      intro v
      calc
        ⟪(LinearMap.adjoint S ∘ₗ S) u, v⟫_𝕜
            = ⟪S u, S v⟫_𝕜 := by
                simpa [LinearMap.comp_apply] using LinearMap.adjoint_inner_left S v (S u)
        _ = ⟪u, v⟫_𝕜 := h_inner_pres u v
    · intro h_gram v
      have h_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h_inner : ⟪S v, S v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
          calc
            ⟪S v, S v⟫_𝕜
                = ⟪(LinearMap.adjoint S ∘ₗ S) v, v⟫_𝕜 := by
                    simpa [LinearMap.comp_apply] using
                      (LinearMap.adjoint_inner_left S v (S v)).symm
            _ = ⟪v, v⟫_𝕜 := by rw [h_gram]; rfl
        have h_re := congrArg RCLike.re h_inner
        simpa [inner_self_eq_norm_sq] using h_re
      nlinarith [norm_nonneg (S v), norm_nonneg v]
  -- Milestone 3: `S* S = id` if and only if every eigenvalue of `S* S` equals `1`.
  have h_gram_iff_eig :
      LinearMap.adjoint S ∘ₗ S = LinearMap.id ↔
        ∀ i : Fin n, h_symm.eigenvalues hn i = 1 := by
    constructor
    · intro h_gram i
      have h_apply : (LinearMap.adjoint S ∘ₗ S) (b i) = (h_symm.eigenvalues hn i : 𝕜) • b i :=
        h_symm.apply_eigenvectorBasis hn i
      have h_eq : (h_symm.eigenvalues hn i : 𝕜) • b i = (1 : 𝕜) • b i := by
        calc
          (h_symm.eigenvalues hn i : 𝕜) • b i
              = (LinearMap.adjoint S ∘ₗ S) (b i) := h_apply.symm
          _ = b i := by rw [h_gram]; rfl
          _ = (1 : 𝕜) • b i := (one_smul 𝕜 (b i)).symm
      have h_ne : b i ≠ 0 := by
        intro h_zero
        have h_norm : ‖b i‖ = 1 := b.orthonormal.1 i
        rw [h_zero, norm_zero] at h_norm
        norm_num at h_norm
      have h_scalar : (h_symm.eigenvalues hn i : 𝕜) = (1 : 𝕜) :=
        smul_left_injective 𝕜 h_ne h_eq
      exact_mod_cast h_scalar
    · intro h_eigs
      apply LinearMap.ext
      intro v
      rw [← b.sum_repr' v]
      simp only [map_sum, map_smul, LinearMap.id_coe, id_eq]
      apply Finset.sum_congr rfl
      intro i _
      have h_apply : (LinearMap.adjoint S ∘ₗ S) (b i) = (h_symm.eigenvalues hn i : 𝕜) • b i :=
        h_symm.apply_eigenvectorBasis hn i
      rw [h_apply, h_eigs i]
      simp
  -- Milestone 4: For nonnegative eigenvalues, `sqrt λ = 1` if and only if `λ = 1`.
  have h_eig_iff_sv :
      (∀ i : Fin n, h_symm.eigenvalues hn i = 1) ↔
        ∀ i : Fin n, Real.sqrt (h_symm.eigenvalues hn i) = 1 := by
    constructor
    · intro h i
      rw [h i, Real.sqrt_one]
    · intro h i
      have h_nonneg : 0 ≤ h_symm.eigenvalues hn i := h_eig_nonneg i
      have h_sq := congrArg (fun x : ℝ => x ^ 2) (h i)
      simpa [Real.sq_sqrt h_nonneg] using h_sq
  exact h_iso_iff_gram.trans (h_gram_iff_eig.trans h_eig_iff_sv)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem hypotheses are jointly satisfiable on a non-trivial
pair of Euclidean spaces (`ℝ²` into `ℝ³`) via the canonical isometric embedding
`(x₀, x₁) ↦ (x₀, x₁, 0)`.
-/
lemma characterization_of_isometries_via_unit_singular_values_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖S v‖ = ‖v‖) ∧
      (∃ v₁ v₂ : EuclideanSpace ℝ (Fin 2), S v₁ ≠ S v₂) := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x =>
        WithLp.toLp 2 (fun j : Fin 3 =>
          match j with
          | ⟨0, _⟩ => x.ofLp ⟨0, by decide⟩
          | ⟨1, _⟩ => x.ofLp ⟨1, by decide⟩
          | ⟨2, _⟩ => 0)
      map_add' := by
        intro x y
        ext j
        fin_cases j <;> simp
      map_smul' := by
        intro c x
        ext j
        fin_cases j <;> simp }
  refine ⟨f, ?_, ?_, ?_⟩
  · simp
  · intro v
    have h_sq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  · refine ⟨0, EuclideanSpace.single 0 1, ?_⟩
    intro h_eq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w.ofLp 0) h_eq
    simp [f] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.characterization_of_isometries_via_unit_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_isometries_via_unit_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.characterization_of_isometries_via_unit_singular_values_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_isometries_via_unit_singular_values_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
