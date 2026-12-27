-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 4
# Target: Theorem: Basis-Invariance Characterization of Scalar Operators
# Markdown Proof: [[Proof of Basis-Invariance Characterization of Scalar Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3C/3D (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽` is generalized from `ℝ` or `ℂ` to any `[Field 𝔽]` satisfying
  `[NeZero (2 : 𝔽)]` (characteristic not equal to 2), which subsumes both `ℝ` and `ℂ`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 3: Primary Target Theorem
/--
Characterizes scalar operators on a finite-dimensional vector space over a field of
characteristic not equal to `2` as precisely those linear operators whose matrix
representation is identical with respect to every finite basis indexed by
`Fin (Module.finrank 𝔽 V)`.
-/
theorem basis_invariance_scalar_operators
    {𝔽 : Type*} [Field 𝔽] [NeZero (2 : 𝔽)]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    (∀ b₁ b₂ : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V,
      LinearMap.toMatrix b₁ b₁ T = LinearMap.toMatrix b₂ b₂ T) ↔
    ∃ c : 𝔽, T = c • LinearMap.id := by
  constructor
  · -- Forward direction: basis-invariant matrix implies scalar operator.
    intro h_inv
    set n := Module.finrank 𝔽 V
    by_cases hn : n = 0
    · -- Boundary case: dim V = 0.
      let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
      refine ⟨0, ?_⟩
      apply b.ext
      intro k
      exact False.elim (by have := k.isLt; linarith)
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let i0 : Fin n := ⟨0, hpos⟩
      let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
      let A : Matrix (Fin n) (Fin n) 𝔽 := LinearMap.toMatrix b b T
      -- Milestone 1: Off-diagonal entries vanish by sign-flipping one basis vector.
      have h_off : ∀ j k : Fin n, j ≠ k → A j k = 0 := by
        intro j k hjk
        let s : Fin n → 𝔽ˣ := fun r => if r = k then -1 else 1
        let u : Module.Basis (Fin n) 𝔽 V := b.unitsSMul s
        have hu_apply : ∀ r : Fin n, u r = (s r : 𝔽) • b r := fun r => by
          simp [u, Module.Basis.unitsSMul_apply, Units.smul_def]
        have hu_k : u k = -b k := by
          simp [hu_apply, s]
        have h_entry : LinearMap.toMatrix u u T j k = -A j k := by
          have h_repr : (LinearMap.toMatrix u u T) j k = u.repr (T (u k)) j :=
            LinearMap.toMatrix_apply u u T j k
          rw [h_repr, hu_k, map_neg, map_neg, Finsupp.coe_neg, Pi.neg_apply]
          have h_u_repr : ∀ v : V, u.repr v j = ((s j)⁻¹ : 𝔽) * b.repr v j := by
            intro v
            simp [u, s, hjk]
          rw [h_u_repr]
          have h_sj : s j = 1 := by simp [s, hjk]
          simp [h_sj, A, LinearMap.toMatrix_apply]
        have h_eq : LinearMap.toMatrix u u T j k = A j k := by
          exact congrFun (congrFun (h_inv u b) j) k
        have h_neg : -A j k = A j k := by rw [← h_entry, h_eq]
        have h_two : (2 : 𝔽) * A j k = 0 := by
          have : A j k + A j k = 0 := by
            calc
              A j k + A j k = -A j k + A j k := by rw [h_neg]
              _ = 0 := neg_add_cancel (A j k)
          simpa [two_mul] using this
        exact (mul_eq_zero.mp h_two).resolve_left (NeZero.ne (2 : 𝔽))
      -- Milestone 2: Action on each basis vector is diagonal.
      have h_diag_action : ∀ k : Fin n, T (b k) = A k k • b k := by
        intro k
        have h_sum : T (b k) = ∑ i : Fin n, A i k • b i := by
          simp [A, LinearMap.toMatrix_apply]
        rw [h_sum]
        rw [Finset.sum_eq_single k]
        · intro i _ hik
          simp [h_off i k hik]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      -- Milestone 3: All diagonal entries are equal via basis swaps.
      have h_diag_eq : ∀ k : Fin n, A k k = A i0 i0 := by
        intro k
        by_cases hk : k = i0
        · rw [hk]
        · let w : Module.Basis (Fin n) 𝔽 V := b.reindex (Equiv.swap i0 k)
          have hw_i0 : w i0 = b k := by
            simp [w, Equiv.swap_apply_left]
          have h_entry : LinearMap.toMatrix w w T i0 i0 = A k k := by
            have h_repr : LinearMap.toMatrix w w T i0 i0 = w.repr (T (w i0)) i0 :=
              LinearMap.toMatrix_apply w w T i0 i0
            rw [h_repr, hw_i0, h_diag_action k, map_smul, Finsupp.coe_smul, Pi.smul_apply]
            have : w.repr (b k) i0 = 1 := by
              rw [← hw_i0, w.repr_self, Finsupp.single_eq_same]
            simp [this]
          have h_eq : LinearMap.toMatrix w w T i0 i0 = A i0 i0 := by
            exact congrFun (congrFun (h_inv w b) i0) i0
          rw [← h_entry, h_eq]
      -- Milestone 4: Conclude T = A i0 i0 • LinearMap.id by agreement on the basis b.
      refine ⟨A i0 i0, ?_⟩
      apply b.ext
      intro k
      calc
        T (b k) = A k k • b k := h_diag_action k
        _ = A i0 i0 • b k := by rw [h_diag_eq k]
        _ = (A i0 i0 • LinearMap.id) (b k) := rfl
  · -- Converse direction: scalar operator has matrix c • 1 in every basis.
    rintro ⟨c, rfl⟩ b₁ b₂
    simp [LinearMap.toMatrix_id]

-- Zone 4: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies a concrete non-degenerate witness over `ℝ` on `Fin 2 → ℝ` with the scalar
operator `T = 2 • id`, confirming that the space is nontrivial of dimension `2`, the
operator is nonzero, and the matrix representation is invariant across all bases.
-/
lemma basis_invariance_scalar_operators_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      T ≠ 0 ∧
      (∀ b₁ b₂ : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
        LinearMap.toMatrix b₁ b₁ T = LinearMap.toMatrix b₂ b₂ T) ∧
      ∃ c : ℝ, T = c • LinearMap.id := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (2 : ℝ) • LinearMap.id
  refine ⟨T, ?_, ?_, ?_, ⟨2, rfl⟩⟩
  · have h_card : Module.finrank ℝ (Fin 2 → ℝ) = Fintype.card (Fin 2) :=
      Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))
    simpa using h_card
  · intro hT
    have h_eval := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f (fun _ => (1 : ℝ)) 0) hT
    norm_num [T] at h_eval
  · exact (basis_invariance_scalar_operators T).mpr ⟨2, rfl⟩

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.basis_invariance_scalar_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_invariance_scalar_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.basis_invariance_scalar_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_invariance_scalar_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
