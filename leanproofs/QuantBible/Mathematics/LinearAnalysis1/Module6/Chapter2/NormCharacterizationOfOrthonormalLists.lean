-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 2
# Target: Proposition: Norm Characterization of Orthonormal Lists
# Markdown Proof: [[Proof of Norm Characterization of Orthonormal Lists]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), the arbitrary
  inner product space is modeled by `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]`,
  and a finite list `e₁, ..., eₘ` is modeled by `e : Fin m → V`.
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`
  and `RCLike` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped InnerProductSpace BigOperators

-- Zone 4: Private Algebraic Helper Lemmas

/--
If `Re(c * z) = 0` for every unit-norm scalar `c` in `𝕜` (`ℝ` or `ℂ`), then `z = 0`.
-/
private lemma eq_zero_of_forall_unit_re_mul_eq_zero
    {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜)
    (h : ∀ c : 𝕜, ‖c‖ = 1 → RCLike.re (c * z) = 0) :
    z = 0 := by
  have h_re : RCLike.re z = 0 := by
    have h1 := h 1 norm_one
    simpa using h1
  have h_im : RCLike.im z = 0 := by
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · have h_decomp := RCLike.re_add_im z
      rw [h_re, hI] at h_decomp
      have hz : z = 0 := by simpa using h_decomp.symm
      rw [hz, map_zero]
    · have hI_norm : ‖(RCLike.I : 𝕜)‖ = 1 := by
        rw [RCLike.norm_I_of_ne_zero]
        intro h_zero
        rw [h_zero, map_zero] at hI
        exact zero_ne_one hI
      have h_mul := h RCLike.I hI_norm
      have h_re_I : RCLike.re (RCLike.I * z) = -RCLike.im z := by
        rw [RCLike.mul_re]
        have h_re_I_zero : RCLike.re (RCLike.I : 𝕜) = 0 := RCLike.I_re
        rw [h_re_I_zero, hI]
        ring
      linarith
  exact RCLike.ext (by simpa using h_re) (by simpa using h_im)

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Forward direction: if `e : Fin m → V` is an orthonormal list in an inner product space `V`
over `𝕜`, then `‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2` for all scalars `a : Fin m → 𝕜`.
-/
theorem norm_sq_eq_sum_norm_sq_of_orthonormal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ} (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (a : Fin m → 𝕜) :
    ‖∑ k : Fin m, a k • e k‖ ^ 2 = ∑ k : Fin m, ‖a k‖ ^ 2 := by
  have h_re :
      ‖∑ k : Fin m, a k • e k‖ ^ 2 =
        RCLike.re ⟪∑ k : Fin m, a k • e k, ∑ l : Fin m, a l • e l⟫_𝕜 := by
    exact (inner_self_eq_norm_sq (𝕜 := 𝕜) (∑ k : Fin m, a k • e k)).symm
  rw [h_re, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, map_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  have h_term :
      ∑ l : Fin m, RCLike.re (starRingEnd 𝕜 (a k) * (a l * ⟪e k, e l⟫_𝕜)) =
        RCLike.re (starRingEnd 𝕜 (a k) * (a k * ⟪e k, e k⟫_𝕜)) := by
    refine Finset.sum_eq_single k ?_ ?_
    · intro l _ hlk
      have h_pair : ⟪e k, e l⟫_𝕜 = 0 := h_ortho.2 (Ne.symm hlk)
      simp [h_pair]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [h_term]
  have h_self : ⟪e k, e k⟫_𝕜 = (1 : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, h_ortho.1 k]
    simp
  rw [h_self, mul_one, RCLike.conj_mul]
  simp

/--
Converse direction: if `‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2` for all scalars
`a : Fin m → 𝕜`, then `e : Fin m → V` is orthonormal in `V`.
-/
theorem orthonormal_of_norm_sq_eq_sum_norm_sq
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ} (e : Fin m → V)
    (h_norm : ∀ a : Fin m → 𝕜, ‖∑ k : Fin m, a k • e k‖ ^ 2 = ∑ k : Fin m, ‖a k‖ ^ 2) :
    Orthonormal 𝕜 e := by
  -- Milestone 1: Unit norms by testing `a = Pi.single j 1`.
  have h_unit : ∀ j : Fin m, ‖e j‖ = 1 := by
    intro j
    have h_app := h_norm (Pi.single j (1 : 𝕜) : Fin m → 𝕜)
    have h_lhs : ∑ k : Fin m, (Pi.single j (1 : 𝕜) : Fin m → 𝕜) k • e k = e j := by
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
      · simp
    have h_rhs : ∑ k : Fin m, ‖(Pi.single j (1 : 𝕜) : Fin m → 𝕜) k‖ ^ 2 = 1 := by
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
      · simp
    rw [h_lhs, h_rhs] at h_app
    nlinarith [norm_nonneg (e j)]
  -- Milestone 2: Pairwise orthogonality by testing `a = Pi.single j 1 + Pi.single k c`
  -- for every unit-norm scalar `c`.
  refine ⟨h_unit, ?_⟩
  intro j k hjk
  apply eq_zero_of_forall_unit_re_mul_eq_zero ⟪e j, e k⟫_𝕜
  intro c hc
  let a : Fin m → 𝕜 := Pi.single j (1 : 𝕜) + Pi.single k c
  have h_app := h_norm a
  have h_lhs : ∑ r : Fin m, a r • e r = e j + c • e k := by
    simp_rw [a, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin m, (Pi.single j (1 : 𝕜) : Fin m → 𝕜) r • e r = e j := by
      refine (Finset.sum_eq_single j ?_ ?_).trans (by simp)
      · intro r _ hrj
        simp [Pi.single_eq_of_ne hrj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ r : Fin m, (Pi.single k c : Fin m → 𝕜) r • e r = c • e k := by
      refine (Finset.sum_eq_single k ?_ ?_).trans (by simp)
      · intro r _ hrk
        simp [Pi.single_eq_of_ne hrk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
  have h_rhs : ∑ r : Fin m, ‖a r‖ ^ 2 = 2 := by
    have h_split :
        ∀ r : Fin m,
          ‖a r‖ ^ 2 =
            ‖(Pi.single j (1 : 𝕜) : Fin m → 𝕜) r‖ ^ 2 + ‖(Pi.single k c : Fin m → 𝕜) r‖ ^ 2 := by
      intro r
      by_cases hrj : r = j
      · subst hrj
        simp [a, Pi.single_eq_of_ne hjk]
      · by_cases hrk : r = k
        · subst hrk
          simp [a, Pi.single_eq_of_ne (Ne.symm hjk)]
        · simp [a, Pi.single_eq_of_ne hrj, Pi.single_eq_of_ne hrk]
    simp_rw [h_split, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin m, ‖(Pi.single j (1 : 𝕜) : Fin m → 𝕜) r‖ ^ 2 = 1 := by
      refine (Finset.sum_eq_single j ?_ ?_).trans (by simp)
      · intro r _ hrj
        simp [Pi.single_eq_of_ne hrj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have h2 : ∑ r : Fin m, ‖(Pi.single k c : Fin m → 𝕜) r‖ ^ 2 = 1 := by
      refine (Finset.sum_eq_single k ?_ ?_).trans (by simp [hc])
      · intro r _ hrk
        simp [Pi.single_eq_of_ne hrk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [h1, h2]
    norm_num
  rw [h_lhs, h_rhs] at h_app
  have h_expand :
      ‖e j + c • e k‖ ^ 2 =
        ‖e j‖ ^ 2 + 2 * RCLike.re ⟪e j, c • e k⟫_𝕜 + ‖c • e k‖ ^ 2 :=
    norm_add_sq (𝕜 := 𝕜) (e j) (c • e k)
  rw [h_expand, h_unit j, norm_smul, hc, h_unit k, inner_smul_right] at h_app
  linarith

/--
Norm characterization of orthonormal lists: a finite list `e : Fin m → V` in an inner
product space `V` over `𝕜` (`ℝ` or `ℂ`) is orthonormal if and only if
`‖∑ k, a k • e k‖ ^ 2 = ∑ k, ‖a k‖ ^ 2` for all scalars `a : Fin m → 𝕜`.
-/
theorem norm_characterization_of_orthonormal_lists
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ} (e : Fin m → V) :
    Orthonormal 𝕜 e ↔
      ∀ a : Fin m → 𝕜, ‖∑ k : Fin m, a k • e k‖ ^ 2 = ∑ k : Fin m, ‖a k‖ ^ 2 := by
  exact ⟨norm_sq_eq_sum_norm_sq_of_orthonormal e, orthonormal_of_norm_sq_eq_sum_norm_sq e⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Non-vacuity witness: the standard basis of `EuclideanSpace ℝ (Fin 2)` satisfies both
sides of `norm_characterization_of_orthonormal_lists`, with distinct basis vectors.
-/
lemma norm_characterization_of_orthonormal_lists_witness :
    ∃ (e : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ e ∧
      (∀ a : Fin 2 → ℝ, ‖∑ k : Fin 2, a k • e k‖ ^ 2 = ∑ k : Fin 2, ‖a k‖ ^ 2) ∧
      e 0 ≠ e 1 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℝ)
  have h_ortho : Orthonormal ℝ e := by
    refine ⟨?_, ?_⟩
    · intro i
      simp [e]
    · intro i j hij
      simp [e, EuclideanSpace.inner_single_left, hij]
  refine ⟨e, h_ortho, (norm_characterization_of_orthonormal_lists e).mp h_ortho, ?_⟩
  intro h_eq
  have h_coord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h_eq
  simp [e] at h_coord

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.norm_sq_eq_sum_norm_sq_of_orthonormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_eq_sum_norm_sq_of_orthonormal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.orthonormal_of_norm_sq_eq_sum_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthonormal_of_norm_sq_eq_sum_norm_sq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.norm_characterization_of_orthonormal_lists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_characterization_of_orthonormal_lists

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.norm_characterization_of_orthonormal_lists_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_characterization_of_orthonormal_lists_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
