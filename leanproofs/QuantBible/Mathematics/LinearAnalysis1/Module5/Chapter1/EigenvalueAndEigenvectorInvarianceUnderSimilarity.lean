-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1 (Module 5 - Eigenvalues and Eigenvectors)
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Proposition: Eigenvalue and Eigenvector Invariance under Similarity
# Markdown Proof: [[Proof of Eigenvalue and Eigenvector Invariance under Similarity]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 5 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to an arbitrary `[Field F]`.
  Invertibility of `S` is represented directly via the canonical equivalence `S : V ≃ₗ[F] V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1

-- Zone 5: Primary Target Theorems
/--
Establishes the first part of the bijective eigenvector correspondence under similarity:
for every scalar `μ` and vector `v`, `v` is an eigenvector of `T` with eigenvalue `μ`
if and only if `S.symm v` is an eigenvector of `S⁻¹ ∘ T ∘ S` with eigenvalue `μ`.
-/
theorem eigenvector_correspondence_under_similarity
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (S : V ≃ₗ[F] V)
    (μ : F)
    (v : V) :
    (v ≠ 0 ∧ T v = μ • v) ↔
      (S.symm v ≠ 0 ∧
        (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) (S.symm v) = μ • S.symm v) := by
  -- Milestone 1: Establish zero-preservation equivalence for the linear equivalence `S.symm`.
  have h_ne_zero : v ≠ 0 ↔ S.symm v ≠ 0 := by
    constructor
    · intro hv h_zero
      apply hv
      have h_eq : v = S (S.symm v) := (S.apply_symm_apply v).symm
      rw [h_eq, h_zero, map_zero]
    · intro h_sv hv
      apply h_sv
      rw [hv, map_zero]
  constructor
  · rintro ⟨hv, hTv⟩
    refine ⟨h_ne_zero.mp hv, ?_⟩
    -- Milestone 2: Forward eigenvector computation using `S (S⁻¹ v) = v` and linearity of `S⁻¹`.
    calc
      (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) (S.symm v)
          = S.symm (T (S (S.symm v))) := rfl
      _ = S.symm (T v) := by rw [S.apply_symm_apply]
      _ = S.symm (μ • v) := by rw [hTv]
      _ = μ • S.symm v := map_smul S.symm μ v
  · rintro ⟨h_sv, h_sim⟩
    refine ⟨h_ne_zero.mpr h_sv, ?_⟩
    -- Milestone 3: Converse eigenvector computation by applying `S` and using `S S⁻¹ = I`.
    have h_applied : S ((S.symm.toLinearMap.comp (T.comp S.toLinearMap)) (S.symm v)) =
        S (μ • S.symm v) := congrArg S h_sim
    calc
      T v = T (S (S.symm v)) := by rw [S.apply_symm_apply]
      _ = S (S.symm (T (S (S.symm v)))) := (S.apply_symm_apply _).symm
      _ = S ((S.symm.toLinearMap.comp (T.comp S.toLinearMap)) (S.symm v)) := rfl
      _ = S (μ • S.symm v) := h_applied
      _ = μ • S (S.symm v) := map_smul S μ (S.symm v)
      _ = μ • v := by rw [S.apply_symm_apply]

/--
Establishes the parenthetical eigenvector correspondence under similarity in terms of `w = S⁻¹ v`:
`w` is an eigenvector of `S⁻¹ ∘ T ∘ S` with eigenvalue `μ` if and only if `S w` is an
eigenvector of `T` with eigenvalue `μ`.
-/
theorem eigenvector_correspondence_under_similarity_symm
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (S : V ≃ₗ[F] V)
    (μ : F)
    (w : V) :
    (w ≠ 0 ∧ (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) w = μ • w) ↔
      (S w ≠ 0 ∧ T (S w) = μ • S w) := by
  have h := eigenvector_correspondence_under_similarity T S μ (S w)
  rw [S.symm_apply_apply] at h
  exact h.symm

/--
Establishes equality of eigenvalue sets under similarity:
`σ(S⁻¹ ∘ T ∘ S) = σ(T)` for every linear operator `T` and invertible operator `S`.
-/
theorem eigenvalue_set_invariance_under_similarity
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (S : V ≃ₗ[F] V) :
    {μ : F | ∃ w : V, w ≠ 0 ∧
        (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) w = μ • w} =
      {μ : F | ∃ v : V, v ≠ 0 ∧ T v = μ • v} := by
  ext μ
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨S w, ?_⟩
    exact (eigenvector_correspondence_under_similarity_symm T S μ w).mp hw
  · rintro ⟨v, hv⟩
    refine ⟨S.symm v, ?_⟩
    exact (eigenvector_correspondence_under_similarity T S μ v).mp hv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the similarity setup is non-vacuously realized on `ℚ × ℚ` by
`T(x₁, x₂) = (x₁, 2x₂)` and `S(x₁, x₂) = (x₁ + x₂, x₂)`, where both `1` and `2`
lie in the common eigenvalue set and `S` is non-identity.
-/
lemma eigenvalue_invariance_witness :
    ∃ (T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) (S : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)),
      S ≠ LinearEquiv.refl ℚ (ℚ × ℚ) ∧
      ({μ : ℚ | ∃ w : ℚ × ℚ, w ≠ 0 ∧
          (S.symm.toLinearMap.comp (T.comp S.toLinearMap)) w = μ • w} =
        {μ : ℚ | ∃ v : ℚ × ℚ, v ≠ 0 ∧ T v = μ • v}) ∧
      (1 : ℚ) ∈ {μ : ℚ | ∃ v : ℚ × ℚ, v ≠ 0 ∧ T v = μ • v} ∧
      (2 : ℚ) ∈ {μ : ℚ | ∃ v : ℚ × ℚ, v ≠ 0 ∧ T v = μ • v} := by
  let T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p => (p.1, 2 * p.2)
      map_add' := fun p q => Prod.ext (by dsimp) (by dsimp; ring)
      map_smul' := fun r p => Prod.ext (by dsimp) (by dsimp; ring) }
  let S : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => Prod.ext (by dsimp; ring) (by dsimp)
      right_inv := fun p => Prod.ext (by dsimp; ring) (by dsimp)
      map_add' := fun p q => Prod.ext (by dsimp; ring) (by dsimp)
      map_smul' := fun r p => Prod.ext (by dsimp; ring) (by dsimp) }
  refine ⟨T, S, ?_, eigenvalue_set_invariance_under_similarity T S, ?_, ?_⟩
  · intro h_eq
    have h_val := congrArg (fun f : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) => (f (0, 1)).1) h_eq
    norm_num [S] at h_val
  · refine ⟨(1, 0), ?_, ?_⟩
    · intro h
      have h1 := congrArg Prod.fst h
      norm_num at h1
    · exact Prod.ext (by dsimp [T]; ring) (by dsimp [T]; ring)
  · refine ⟨(0, 1), ?_, ?_⟩
    · intro h
      have h2 := congrArg Prod.snd h
      norm_num at h2
    · exact Prod.ext (by dsimp [T]; ring) (by dsimp [T])

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.eigenvector_correspondence_under_similarity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvector_correspondence_under_similarity

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.eigenvector_correspondence_under_similarity_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvector_correspondence_under_similarity_symm

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.eigenvalue_set_invariance_under_similarity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_set_invariance_under_similarity

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.eigenvalue_invariance_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_invariance_witness

end QuantBible.LinearAnalysis1.Module5.Chapter1
