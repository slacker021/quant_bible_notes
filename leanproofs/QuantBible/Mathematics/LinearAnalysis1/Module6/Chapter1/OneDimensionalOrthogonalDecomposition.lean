-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 1
# Target: Theorem: One-Dimensional Orthogonal Decomposition
# Markdown Proof: [[Proof of One-Dimensional Orthogonal Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), and the arbitrary
  inner product space is modeled by `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]`.
  Because Mathlib's `InnerProductSpace 𝕜 V` is conjugate-linear in the first slot and linear
  in the second slot, the explicit scalar coefficient is `c = ⟪v, u⟫_𝕜 / (‖v‖ : 𝕜) ^ 2`
  (which agrees with `⟪u, v⟫_𝕜 / ‖v‖ ^ 2` over `ℝ` and yields the exact same unique pair
  `(c, w)` satisfying `u = c • v + w` and `⟪w, v⟫_𝕜 = 0`).
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`
  and `RCLike` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
One-Dimensional Orthogonal Decomposition: for any vectors `u, v : V` in an inner product space
over `𝕜 ∈ {ℝ, ℂ}` with `v ≠ 0`, there exists a unique pair `(c, w) ∈ 𝕜 × V` such that
`u = c • v + w` and `⟪w, v⟫_𝕜 = 0`.
-/
theorem one_dimensional_orthogonal_decomposition
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V)
    (hv : v ≠ 0) :
    ∃! p : 𝕜 × V, u = p.1 • v + p.2 ∧ ⟪p.2, v⟫_𝕜 = 0 := by
  -- Milestone 1: Positive-definiteness of the induced norm ensures `‖v‖ ^ 2 ≠ 0`.
  have h_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h_norm_sq_real_pos : (0 : ℝ) < ‖v‖ ^ 2 := by positivity
  have h_norm_sq_ne_zero : ((‖v‖ : 𝕜) ^ 2) ≠ 0 := by
    have h_cast_ne : ((‖v‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
      exact_mod_cast (ne_of_gt h_norm_sq_real_pos)
    simpa [RCLike.ofReal_pow] using h_cast_ne
  -- Milestone 2: Define the canonical scalar projection and orthogonal residual.
  let c : 𝕜 := ⟪v, u⟫_𝕜 / ((‖v‖ : 𝕜) ^ 2)
  let w : V := u - c • v
  -- Milestone 3: Verify the inner product of `v` with itself equals `(‖v‖ : 𝕜) ^ 2`.
  have h_inner_self : ⟪v, v⟫_𝕜 = ((‖v‖ : 𝕜) ^ 2) := by
    simpa [RCLike.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v)
  -- Milestone 4: Verify existence (`u = c • v + w` and `⟪w, v⟫_𝕜 = 0`).
  have h_decomp : u = c • v + w := by
    dsimp [w]
    abel
  have h_inner_vw : ⟪v, w⟫_𝕜 = 0 := by
    calc
      ⟪v, w⟫_𝕜 = ⟪v, u - c • v⟫_𝕜 := rfl
      _ = ⟪v, u⟫_𝕜 - ⟪v, c • v⟫_𝕜 := inner_sub_right v u (c • v)
      _ = ⟪v, u⟫_𝕜 - c * ⟪v, v⟫_𝕜 := by rw [inner_smul_right]
      _ = ⟪v, u⟫_𝕜 - (⟪v, u⟫_𝕜 / ((‖v‖ : 𝕜) ^ 2)) * ((‖v‖ : 𝕜) ^ 2) := by
        rw [h_inner_self]
      _ = ⟪v, u⟫_𝕜 - ⟪v, u⟫_𝕜 := by
        rw [div_mul_cancel₀ _ h_norm_sq_ne_zero]
      _ = 0 := sub_self _
  have h_ortho : ⟪w, v⟫_𝕜 = 0 := inner_eq_zero_symm.mp h_inner_vw
  -- Milestone 5: Package existence and prove uniqueness of `(c, w)`.
  refine ⟨(c, w), ⟨h_decomp, h_ortho⟩, ?_⟩
  rintro ⟨c', w'⟩ ⟨h_decomp', h_ortho'⟩
  have h_inner_vw' : ⟪v, w'⟫_𝕜 = 0 := inner_eq_zero_symm.mpr h_ortho'
  have h_eq_mul : ⟪v, u⟫_𝕜 = c' * ((‖v‖ : 𝕜) ^ 2) := by
    calc
      ⟪v, u⟫_𝕜 = ⟪v, c' • v + w'⟫_𝕜 := by rw [h_decomp']
      _ = ⟪v, c' • v⟫_𝕜 + ⟪v, w'⟫_𝕜 := inner_add_right v (c' • v) w'
      _ = c' * ⟪v, v⟫_𝕜 + 0 := by rw [inner_smul_right, h_inner_vw']
      _ = c' * ((‖v‖ : 𝕜) ^ 2) := by rw [add_zero, h_inner_self]
  have h_c_eq : c' = c := by
    dsimp [c]
    exact eq_div_of_mul_eq h_norm_sq_ne_zero h_eq_mul.symm
  have h_w_eq : w' = w := by
    dsimp [w]
    rw [← h_c_eq, h_decomp']
    abel
  exact Prod.ext h_c_eq h_w_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of `one_dimensional_orthogonal_decomposition` are jointly
satisfiable in `EuclideanSpace ℝ (Fin 2)` with `u = (1, 1)` and `v = (1, 0) ≠ 0`, yielding
the explicit non-degenerate decomposition `c = 1` and `w = (0, 1)`.
-/
lemma one_dimensional_orthogonal_decomposition_witness :
    ∃ (u v w : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      v ≠ 0 ∧
      u = c • v + w ∧
      ⟪w, v⟫_ℝ = 0 ∧
      c = 1 ∧
      w ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  refine ⟨u, v, w, 1, ?_, ?_, ?_, rfl, ?_⟩
  · intro hv
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
    norm_num [v] at h0
  · ext i
    fin_cases i <;> norm_num [u, v, w]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, w, v]
  · intro hw
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hw
    norm_num [w] at h1

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.one_dimensional_orthogonal_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dimensional_orthogonal_decomposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.one_dimensional_orthogonal_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dimensional_orthogonal_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
