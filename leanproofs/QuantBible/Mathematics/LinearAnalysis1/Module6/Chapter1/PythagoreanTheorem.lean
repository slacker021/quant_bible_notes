-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 1
# Target: Theorem: Pythagorean Theorem in Inner Product Spaces
# Markdown Proof: [[Proof of the Pythagorean Theorem in Inner Product Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.13
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives conjugate orthogonality `⟪v, u⟫_𝕜 = 0` from `⟪u, v⟫_𝕜 = 0`
using conjugate symmetry of the inner product and `star 0 = 0`.
-/
private lemma conj_orthogonal_of_orthogonal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {u v : V}
    (h_orth : inner 𝕜 u v = 0) :
    inner 𝕜 v u = 0 := by
  calc
    inner 𝕜 v u = starRingEnd 𝕜 (inner 𝕜 u v) := (inner_conj_symm v u).symm
    _ = starRingEnd 𝕜 (0 : 𝕜) := by rw [h_orth]
    _ = 0 := map_zero (starRingEnd 𝕜)

-- Zone 5: Primary Target Theorems
/--
Establishes the Pythagorean identity `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`
for any two orthogonal vectors `u, v` in an arbitrary inner product space
over `ℝ` or `ℂ`.
-/
theorem pythagorean_theorem
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V)
    (h_orth : inner 𝕜 u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Milestone 1: Conjugate symmetry gives `⟪v, u⟫_𝕜 = 0`.
  have h_orth_symm : inner 𝕜 v u = 0 := conj_orthogonal_of_orthogonal h_orth
  -- Milestone 2: Expand `⟪u + v, u + v⟫_𝕜` using bilinearity/sesquilinearity.
  have h_expand :
      ((‖u + v‖ : 𝕜) ^ 2) = ((‖u‖ : 𝕜) ^ 2 + (‖v‖ : 𝕜) ^ 2) := by
    calc
      ((‖u + v‖ : 𝕜) ^ 2)
          = inner 𝕜 (u + v) (u + v) := (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (u + v)).symm
      _ = inner 𝕜 u (u + v) + inner 𝕜 v (u + v) := inner_add_left u v (u + v)
      _ = (inner 𝕜 u u + inner 𝕜 u v) + (inner 𝕜 v u + inner 𝕜 v v) := by
            rw [inner_add_right u u v, inner_add_right v u v]
      _ = (inner 𝕜 u u + 0) + (0 + inner 𝕜 v v) := by
            rw [h_orth, h_orth_symm]
      _ = inner 𝕜 u u + inner 𝕜 v v := by simp
      _ = ((‖u‖ : 𝕜) ^ 2) + ((‖v‖ : 𝕜) ^ 2) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
  -- Milestone 3: Cast back from `𝕜` to `ℝ`.
  exact_mod_cast h_expand

/--
Over `ℝ`, the Pythagorean identity holds if and only if `u` and `v` are orthogonal.
-/
theorem pythagorean_iff_orthogonal_real
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ↔ inner ℝ u v = 0 := by
  have h_exp : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    calc
      ‖u + v‖ ^ 2 = inner ℝ (u + v) (u + v) := (real_inner_self_eq_norm_sq (u + v)).symm
      _ = inner ℝ u (u + v) + inner ℝ v (u + v) := inner_add_left u v (u + v)
      _ = (inner ℝ u u + inner ℝ u v) + (inner ℝ v u + inner ℝ v v) := by
            rw [inner_add_right u u v, inner_add_right v u v]
      _ = inner ℝ u u + 2 * inner ℝ u v + inner ℝ v v := by
            rw [real_inner_comm v u]; ring
      _ = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v]
  constructor
  · intro h_pyth
    linarith
  · intro h_orth
    linarith

/--
Over `ℂ`, the Pythagorean identity holds if and only if `Re ⟪u, v⟫_ℂ = 0`.
-/
theorem pythagorean_iff_re_inner_zero_complex
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ↔ (inner ℂ u v).re = 0 := by
  have h_exp : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (inner ℂ u v).re + ‖v‖ ^ 2 := by
    have h_c :
        ((‖u + v‖ : ℂ) ^ 2)
          = ((‖u‖ : ℂ) ^ 2) + (inner ℂ u v + starRingEnd ℂ (inner ℂ u v)) + ((‖v‖ : ℂ) ^ 2) := by
      calc
        ((‖u + v‖ : ℂ) ^ 2)
            = inner ℂ (u + v) (u + v) := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + v)).symm
        _ = inner ℂ u (u + v) + inner ℂ v (u + v) := inner_add_left u v (u + v)
        _ = (inner ℂ u u + inner ℂ u v) + (inner ℂ v u + inner ℂ v v) := by
              rw [inner_add_right u u v, inner_add_right v u v]
        _ = inner ℂ u u + (inner ℂ u v + starRingEnd ℂ (inner ℂ u v)) + inner ℂ v v := by
              rw [← inner_conj_symm v u]; ring
        _ = ((‖u‖ : ℂ) ^ 2) + (inner ℂ u v + starRingEnd ℂ (inner ℂ u v)) + ((‖v‖ : ℂ) ^ 2) := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
              rfl
    have h_re := congrArg Complex.re h_c
    norm_cast at h_re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at h_re
    linarith
  constructor
  · intro h_pyth
    linarith
  · intro h_re_zero
    linarith

/--
Boundary case: if `u = 0`, the Pythagorean identity holds directly.
-/
lemma pythagorean_zero_left
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v : V) :
    ‖(0 : V) + v‖ ^ 2 = ‖(0 : V)‖ ^ 2 + ‖v‖ ^ 2 :=
  pythagorean_theorem (𝕜 := 𝕜) (0 : V) v (inner_zero_left v)

/--
Boundary case: if `v = 0`, the Pythagorean identity holds directly.
-/
lemma pythagorean_zero_right
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u : V) :
    ‖u + (0 : V)‖ ^ 2 = ‖u‖ ^ 2 + ‖(0 : V)‖ ^ 2 :=
  pythagorean_theorem (𝕜 := 𝕜) u (0 : V) (inner_zero_right u)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `pythagorean_theorem` are jointly satisfiable
by explicit nonzero orthogonal vectors `e₀ = (1, 0)` and `e₁ = (0, 1)` in
`EuclideanSpace 𝕜 (Fin 2)` for any `𝕜 ∈ {ℝ, ℂ}`.
-/
lemma pythagorean_theorem_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧
      v ≠ 0 ∧
      u ≠ v ∧
      inner 𝕜 u v = 0 ∧
      ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [u] at h0
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 1) h
    simp [v] at h1
  have huv : u ≠ v := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [u, v] at h0
  have h_orth : inner 𝕜 u v = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  exact ⟨u, v, hu, hv, huv, h_orth, pythagorean_theorem u v h_orth⟩

/--
Counterexample to the naive converse over `ℂ`: `u = 1` and `v = i` in `ℂ`
satisfy `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2` yet `⟪u, v⟫_ℂ ≠ 0`.
-/
lemma pythagorean_converse_counterexample_complex :
    ∃ (u v : ℂ),
      ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 ∧ inner ℂ u v ≠ 0 := by
  refine ⟨1, Complex.I, ?_, ?_⟩
  · rw [pythagorean_iff_re_inner_zero_complex]
    simp
  · simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_iff_orthogonal_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_iff_orthogonal_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_iff_re_inner_zero_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_iff_re_inner_zero_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_zero_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_zero_left

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_zero_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_zero_right

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_theorem_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.pythagorean_converse_counterexample_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pythagorean_converse_counterexample_complex

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
