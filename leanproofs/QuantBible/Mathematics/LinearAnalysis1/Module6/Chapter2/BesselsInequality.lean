-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PythagoreanTheorem

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Theorem: Bessel's Inequality and Span Equality Criterion
# Markdown Proof: [[Proof of Bessel's Inequality and Span Equality Criterion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.32 / 6.34
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
  Note that Mathlib's `inner 𝕜 x y` is conjugate-linear in the first slot and linear
  in the second slot; because `‖inner 𝕜 v (e k)‖ = ‖inner 𝕜 (e k) v‖`, the statement
  of Bessel's inequality and its equality criterion are invariant under this convention.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped InnerProductSpace
open QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that for an orthonormal list `e : Fin m → V`, the orthogonal projection
`u = ∑ k, ⟪e k, v⟫_𝕜 • e k` satisfies `⟪e j, v - u⟫_𝕜 = 0` for every index `j`.
-/
private lemma inner_residual_eq_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V)
    (j : Fin m) :
    inner 𝕜 (e j) (v - ∑ k : Fin m, inner 𝕜 (e k) v • e k) = 0 := by
  have h_ite : ∀ k : Fin m, inner 𝕜 (e j) (e k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp h_ortho j
  calc
    inner 𝕜 (e j) (v - ∑ k : Fin m, inner 𝕜 (e k) v • e k)
        = inner 𝕜 (e j) v - inner 𝕜 (e j) (∑ k : Fin m, inner 𝕜 (e k) v • e k) :=
            inner_sub_right (e j) v _
    _ = inner 𝕜 (e j) v - ∑ k : Fin m, inner 𝕜 (e j) (inner 𝕜 (e k) v • e k) := by
          rw [inner_sum]
    _ = inner 𝕜 (e j) v - ∑ k : Fin m, inner 𝕜 (e k) v * inner 𝕜 (e j) (e k) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          exact inner_smul_right (e j) (e k) (inner 𝕜 (e k) v)
    _ = inner 𝕜 (e j) v - ∑ k : Fin m, inner 𝕜 (e k) v * (if j = k then 1 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [h_ite k]
    _ = inner 𝕜 (e j) v - inner 𝕜 (e j) v := by
          simp
    _ = 0 := sub_self _

/--
Computes the squared norm of a linear combination of an orthonormal list
as the sum of squared moduli of its coefficients.
-/
private lemma norm_sq_sum_orthonormal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (a : Fin m → 𝕜) :
    ‖∑ k : Fin m, a k • e k‖ ^ 2 = ∑ k : Fin m, ‖a k‖ ^ 2 := by
  have h_ite : ∀ j k : Fin m, inner 𝕜 (e j) (e k) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp h_ortho
  have h_inner :
      inner 𝕜 (∑ j : Fin m, a j • e j) (∑ k : Fin m, a k • e k) =
        ∑ k : Fin m, ((‖a k‖ : 𝕜) ^ 2) := by
    calc
      inner 𝕜 (∑ j : Fin m, a j • e j) (∑ k : Fin m, a k • e k)
          = ∑ j : Fin m, inner 𝕜 (a j • e j) (∑ k : Fin m, a k • e k) := sum_inner _ _ _
      _ = ∑ j : Fin m, ∑ k : Fin m, inner 𝕜 (a j • e j) (a k • e k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact inner_sum _ _ _
      _ = ∑ j : Fin m, ∑ k : Fin m,
            starRingEnd 𝕜 (a j) * a k * inner 𝕜 (e j) (e k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_left, inner_smul_right, mul_assoc]
      _ = ∑ j : Fin m, ∑ k : Fin m,
            starRingEnd 𝕜 (a j) * a k * (if j = k then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [h_ite j k]
      _ = ∑ j : Fin m, starRingEnd 𝕜 (a j) * a j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp
      _ = ∑ j : Fin m, ((‖a j‖ : 𝕜) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact RCLike.conj_mul (a j)
  have h_cast :
      ((‖∑ k : Fin m, a k • e k‖ : 𝕜) ^ 2) = ∑ k : Fin m, ((‖a k‖ : 𝕜) ^ 2) := by
    calc
      ((‖∑ k : Fin m, a k • e k‖ : 𝕜) ^ 2)
          = inner 𝕜 (∑ j : Fin m, a j • e j) (∑ k : Fin m, a k • e k) :=
              (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) _).symm
      _ = ∑ k : Fin m, ((‖a k‖ : 𝕜) ^ 2) := h_inner
  exact_mod_cast h_cast

/--
Establishes the orthogonal decomposition identity
`‖v‖ ^ 2 = ∑ k, ‖⟪v, e k⟫_𝕜‖ ^ 2 + ‖v - ∑ k, ⟪e k, v⟫_𝕜 • e k‖ ^ 2`
for any orthonormal list `e : Fin m → V` and vector `v : V`.
-/
private lemma bessels_decomposition
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ‖v‖ ^ 2 =
      (∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2) +
        ‖v - ∑ k : Fin m, inner 𝕜 (e k) v • e k‖ ^ 2 := by
  let u : V := ∑ k : Fin m, inner 𝕜 (e k) v • e k
  let w : V := v - u
  have h_vw : v = u + w := by
    simp [u, w]
  -- Milestone 1: Show `⟪u, w⟫_𝕜 = 0` using orthogonality of `w` to each `e j`.
  have h_orth : inner 𝕜 u w = 0 := by
    calc
      inner 𝕜 u w
          = ∑ j : Fin m, inner 𝕜 (inner 𝕜 (e j) v • e j) w := sum_inner _ _ _
      _ = ∑ j : Fin m, starRingEnd 𝕜 (inner 𝕜 (e j) v) * inner 𝕜 (e j) w := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact inner_smul_left (e j) w (inner 𝕜 (e j) v)
      _ = ∑ j : Fin m, starRingEnd 𝕜 (inner 𝕜 (e j) v) * 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [inner_residual_eq_zero e h_ortho v j]
      _ = 0 := by simp
  -- Milestone 2: Apply the Pythagorean theorem from Chapter 1 to `v = u + w`.
  have h_pyth : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [h_vw]
    exact pythagorean_theorem u w h_orth
  -- Milestone 3: Compute `‖u‖ ^ 2` by the norm characterization of orthonormal lists.
  have h_norm_u : ‖u‖ ^ 2 = ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 := by
    rw [norm_sq_sum_orthonormal e h_ortho (fun k => inner 𝕜 (e k) v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_inner_symm]
  rw [h_pyth, h_norm_u]

-- Zone 5: Primary Target Theorems
/--
Establishes Bessel's inequality: for any orthonormal list `e : Fin m → V`
and any vector `v` in an arbitrary inner product space over `ℝ` or `ℂ`,
`∑ k : Fin m, ‖⟪v, e k⟫_𝕜‖ ^ 2 ≤ ‖v‖ ^ 2`.
-/
theorem bessels_inequality
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h_decomp := bessels_decomposition e h_ortho v
  have h_nonneg : 0 ≤ ‖v - ∑ k : Fin m, inner 𝕜 (e k) v • e k‖ ^ 2 := sq_nonneg _
  linarith

/--
Establishes the span equality criterion for Bessel's inequality: equality holds
if and only if `v ∈ Submodule.span 𝕜 (Set.range e)`.
-/
theorem bessels_equality_iff_mem_span
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (h_ortho : Orthonormal 𝕜 e)
    (v : V) :
    ∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2 = ‖v‖ ^ 2 ↔
      v ∈ Submodule.span 𝕜 (Set.range e) := by
  let u : V := ∑ k : Fin m, inner 𝕜 (e k) v • e k
  let w : V := v - u
  have h_decomp : ‖v‖ ^ 2 = (∑ k : Fin m, ‖inner 𝕜 v (e k)‖ ^ 2) + ‖w‖ ^ 2 :=
    bessels_decomposition e h_ortho v
  constructor
  · -- Forward direction: equality implies `w = 0`, so `v = u ∈ span(e)`.
    intro h_eq
    have h_w_sq : ‖w‖ ^ 2 = 0 := by linarith
    have h_w_norm : ‖w‖ = 0 := sq_eq_zero_iff.mp h_w_sq
    have h_w_zero : w = 0 := norm_eq_zero.mp h_w_norm
    have h_v_eq_u : v = u := sub_eq_zero.mp h_w_zero
    rw [h_v_eq_u]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · -- Converse direction: `v ∈ span(e)` implies `v = u`, so `w = 0` and equality holds.
    intro h_mem
    have h_repr : ∃ a : Fin m → 𝕜, v = ∑ k : Fin m, a k • e k := by
      have h_mem' : v ∈ Submodule.span 𝕜 (Set.range e) := h_mem
      rw [Submodule.mem_span_range_iff_exists_fun] at h_mem'
      rcases h_mem' with ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    rcases h_repr with ⟨a, ha⟩
    have h_coeff : ∀ j : Fin m, inner 𝕜 (e j) v = a j := by
      intro j
      have h_ite : ∀ k : Fin m, inner 𝕜 (e j) (e k) = if j = k then 1 else 0 :=
        orthonormal_iff_ite.mp h_ortho j
      calc
        inner 𝕜 (e j) v
            = inner 𝕜 (e j) (∑ k : Fin m, a k • e k) := by rw [ha]
        _ = ∑ k : Fin m, inner 𝕜 (e j) (a k • e k) := inner_sum _ _ _
        _ = ∑ k : Fin m, a k * inner 𝕜 (e j) (e k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              exact inner_smul_right (e j) (e k) (a k)
        _ = ∑ k : Fin m, a k * (if j = k then 1 else 0) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [h_ite k]
        _ = a j := by simp
    have h_u_eq_v : u = v := by
      calc
        u = ∑ k : Fin m, a k • e k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [h_coeff k]
        _ = v := ha.symm
    have h_w_zero : w = 0 := sub_eq_zero.mpr h_u_eq_v.symm
    rw [h_w_zero, norm_zero] at h_decomp
    linarith

/--
Boundary case (`m = 0`): for the empty orthonormal list, equality in Bessel's
inequality holds if and only if `v = 0`.
-/
lemma bessels_equality_empty_list
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (e : Fin 0 → V)
    (v : V) :
    ∑ k : Fin 0, ‖inner 𝕜 v (e k)‖ ^ 2 = ‖v‖ ^ 2 ↔ v = 0 := by
  simp [eq_comm]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `bessels_inequality` and
`bessels_equality_iff_mem_span` are jointly satisfiable in
`EuclideanSpace 𝕜 (Fin 2)` with `e 0 = (1, 0)`, exhibiting both a strict
inequality witness `v = (1, 1)` outside the span and an equality witness
`v' = (1, 0)` inside the span.
-/
lemma bessels_inequality_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (e : Fin 1 → EuclideanSpace 𝕜 (Fin 2)) (v v' : EuclideanSpace 𝕜 (Fin 2)),
      Orthonormal 𝕜 e ∧
      v ≠ 0 ∧
      v' ≠ 0 ∧
      v ≠ v' ∧
      (∑ k : Fin 1, ‖inner 𝕜 v (e k)‖ ^ 2) < ‖v‖ ^ 2 ∧
      v ∉ Submodule.span 𝕜 (Set.range e) ∧
      (∑ k : Fin 1, ‖inner 𝕜 v' (e k)‖ ^ 2) = ‖v'‖ ^ 2 ∧
      v' ∈ Submodule.span 𝕜 (Set.range e) := by
  let e : Fin 1 → EuclideanSpace 𝕜 (Fin 2) := fun _ => WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v' : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h_ortho : Orthonormal 𝕜 e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
    have h_norm_sq : ‖e 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, Fin.sum_univ_two]
    exact_mod_cast h_norm_sq
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [v] at h0
  have hv'_ne : v' ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [v'] at h0
  have hvv' : v ≠ v' := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 1) h
    simp [v, v'] at h1
  have h_v'_mem : v' ∈ Submodule.span 𝕜 (Set.range e) :=
    Submodule.subset_span ⟨0, rfl⟩
  have h_v'_eq : (∑ k : Fin 1, ‖inner 𝕜 v' (e k)‖ ^ 2) = ‖v'‖ ^ 2 :=
    (bessels_equality_iff_mem_span e h_ortho v').mpr h_v'_mem
  have h_v_not_mem : v ∉ Submodule.span 𝕜 (Set.range e) := by
    intro h_mem
    rw [Submodule.mem_span_range_iff_exists_fun] at h_mem
    rcases h_mem with ⟨a, ha⟩
    have h1 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 1) ha
    simp [e, v] at h1
  have h_v_le : (∑ k : Fin 1, ‖inner 𝕜 v (e k)‖ ^ 2) ≤ ‖v‖ ^ 2 :=
    bessels_inequality e h_ortho v
  have h_v_ne_eq : (∑ k : Fin 1, ‖inner 𝕜 v (e k)‖ ^ 2) ≠ ‖v‖ ^ 2 := by
    intro h_eq
    exact h_v_not_mem ((bessels_equality_iff_mem_span e h_ortho v).mp h_eq)
  have h_v_lt : (∑ k : Fin 1, ‖inner 𝕜 v (e k)‖ ^ 2) < ‖v‖ ^ 2 :=
    lt_of_le_of_ne h_v_le h_v_ne_eq
  exact ⟨e, v, v', h_ortho, hv_ne, hv'_ne, hvv', h_v_lt, h_v_not_mem, h_v'_eq, h_v'_mem⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.bessels_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.bessels_equality_iff_mem_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_equality_iff_mem_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.bessels_equality_empty_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_equality_empty_list

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.bessels_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bessels_inequality_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
