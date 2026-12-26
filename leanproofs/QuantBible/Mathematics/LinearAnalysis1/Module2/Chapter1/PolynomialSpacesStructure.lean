import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 1
# Target: Propositions 1, 2, and 3: Structure and Dimensionality of Polynomial Spaces
# Markdown Proof: [[Proof of Structure and Dimensionality of Polynomial Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2A
# Signature Fidelity Note: Every proposition mirrors the Markdown proof 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽] [Infinite 𝔽]`
  (with explicit specialization corollaries for `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[Field 𝔽] [Infinite 𝔽]` (and `[DecidableEq 𝔽]`
  locally where required).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

open Polynomial

-- Zone 3: Domain Definitions and Bridge Lemmas

/--
The `k`-th monomial function `z ↦ z^k` over a field `𝔽`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 1.24.
-/
def monomialFn (𝔽 : Type*) [Field 𝔽] (k : ℕ) : 𝔽 → 𝔽 :=
  fun z => z ^ k

/--
The set of all polynomial functions `p : 𝔽 → 𝔽`, defined as functions admitting a finite
linear combination representation `p(z) = ∑_{k=0}^m a_k z^k` for some `m : ℕ` and `a : ℕ → 𝔽`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 1.24 / 1.35.
-/
def polynomialFunctionSet (𝔽 : Type*) [Field 𝔽] : Set (𝔽 → 𝔽) :=
  { p | ∃ (m : ℕ) (a : ℕ → 𝔽), ∀ z : 𝔽, p z = ∑ k ∈ Finset.range (m + 1), a k * z ^ k }

/--
Verifies that a function belongs to `polynomialFunctionSet 𝔽` if and only if it is the
evaluation map of some formal polynomial in `Polynomial 𝔽`.
-/
lemma mem_polynomialFunctionSet_iff_eval {𝔽 : Type*} [Field 𝔽] (p : 𝔽 → 𝔽) :
    p ∈ polynomialFunctionSet 𝔽 ↔ ∃ P : 𝔽[X], ∀ z : 𝔽, p z = P.eval z := by
  constructor
  · rintro ⟨m, a, h⟩
    refine ⟨∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k, ?_⟩
    intro z
    rw [h z]
    change _ = (Polynomial.evalRingHom z)
      (∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k)
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  · rintro ⟨P, h⟩
    refine ⟨P.natDegree, fun k => P.coeff k, ?_⟩
    intro z
    rw [h z, Polynomial.eval_eq_sum_range]

-- Zone 4: Private Algebraic Helper Lemmas

/--
Evaluates a finite sum of monomials at zero, isolating the constant term.
-/
private lemma eval_sum_zero {𝔽 : Type*} [Field 𝔽] (m : ℕ) (a : ℕ → 𝔽) :
    ∑ k ∈ Finset.range (m + 1), a k * (0 : 𝔽) ^ k = a 0 := by
  rw [Finset.sum_range_succ']
  simp

/--
Verifies that any function represented as a sum up to degree `m` can be padded with zeros
to any larger bound `N ≥ m` without changing its values.
-/
private lemma sum_range_pad {𝔽 : Type*} [Field 𝔽] {m N : ℕ} (h : m ≤ N) (a : ℕ → 𝔽) (z : 𝔽) :
    ∑ k ∈ Finset.range (m + 1), a k * z ^ k =
      ∑ k ∈ Finset.range (N + 1), (if k ≤ m then a k else 0) * z ^ k := by
  have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.add_le_add_right h 1)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [hk_le]
  · intro k _ hk_not
    have hk_gt : ¬ k ≤ m := by
      intro hle
      exact hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [hk_gt]

-- Zone 5: Primary Target Theorems

section Proposition1

/--
The subspace `𝒫(𝔽)` of polynomial functions inside the function space `𝔽 → 𝔽`,
verified via the three subspace criterion conditions.
-/
def polynomialSubspace (𝔽 : Type*) [Field 𝔽] : Submodule 𝔽 (𝔽 → 𝔽) where
  carrier := polynomialFunctionSet 𝔽
  zero_mem' := by
    refine ⟨0, fun _ => 0, ?_⟩
    intro z
    simp
  add_mem' := by
    rintro p q ⟨m, a, hp⟩ ⟨n, b, hq⟩
    let N := max m n
    refine ⟨N, fun k => (if k ≤ m then a k else 0) + (if k ≤ n then b k else 0), ?_⟩
    intro z
    change p z + q z = _
    rw [hp z, hq z, sum_range_pad (le_max_left m n) a z, sum_range_pad (le_max_right m n) b z]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  smul_mem' := by
    rintro c p ⟨m, a, hp⟩
    refine ⟨m, fun k => c * a k, ?_⟩
    intro z
    change c * p z = _
    rw [hp z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/--
Every monomial function `z ↦ z^k` belongs to `polynomialSubspace 𝔽`.
-/
lemma monomialFn_mem_polynomialSubspace {𝔽 : Type*} [Field 𝔽] (k : ℕ) :
    monomialFn 𝔽 k ∈ polynomialSubspace 𝔽 := by
  refine ⟨k, fun j => if j = k then 1 else 0, ?_⟩
  intro z
  unfold monomialFn
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk_not
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk_not

/--
The subspace `𝒫_m(𝔽)` of polynomial functions of degree at most `m`, defined as the span
of the monomial functions `1, z, ..., z^m` inside `𝔽 → 𝔽`.
-/
def boundedPolynomialSubspace (𝔽 : Type*) [Field 𝔽] (m : ℕ) : Submodule 𝔽 (𝔽 → 𝔽) :=
  Submodule.span 𝔽 ((monomialFn 𝔽) '' (Finset.range (m + 1) : Set ℕ))

/--
Establishes that `𝒫_m(𝔽)` is a subspace of `𝒫(𝔽)`.
-/
theorem boundedPolynomialSubspace_le_polynomialSubspace (𝔽 : Type*) [Field 𝔽] (m : ℕ) :
    boundedPolynomialSubspace 𝔽 m ≤ polynomialSubspace 𝔽 := by
  unfold boundedPolynomialSubspace
  refine Submodule.span_le.mpr ?_
  rintro p ⟨k, _, rfl⟩
  exact monomialFn_mem_polynomialSubspace k

/--
Establishes that a function lies in `𝒫_m(𝔽)` if and only if it admits a polynomial
representation of degree at most `m`.
-/
theorem mem_boundedPolynomialSubspace_iff {𝔽 : Type*} [Field 𝔽] (m : ℕ) (p : 𝔽 → 𝔽) :
    p ∈ boundedPolynomialSubspace 𝔽 m ↔
      ∃ a : ℕ → 𝔽, ∀ z : 𝔽, p z = ∑ k ∈ Finset.range (m + 1), a k * z ^ k := by
  constructor
  · intro hp
    unfold boundedPolynomialSubspace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro q ⟨k, hk, rfl⟩
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_coe.mp hk |> Finset.mem_range.mp)
      refine ⟨fun j => if j = k then 1 else 0, ?_⟩
      intro z
      unfold monomialFn
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)) hk_not
    · refine ⟨fun _ => 0, ?_⟩
      intro z
      simp
    · rintro q r _ _ ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨fun k => a k + b k, ?_⟩
      intro z
      change q z + r z = _
      rw [ha z, hb z, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rintro c q _ ⟨a, ha⟩
      refine ⟨fun k => c * a k, ?_⟩
      intro z
      change c * q z = _
      rw [ha z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  · rintro ⟨a, ha⟩
    have hp_eq : p = ∑ k ∈ Finset.range (m + 1), a k • monomialFn 𝔽 k := by
      funext z
      rw [ha z]
      simp [monomialFn]
    rw [hp_eq]
    refine Submodule.sum_mem _ fun k hk => ?_
    refine Submodule.smul_mem _ (a k) ?_
    exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩

end Proposition1

section Proposition2

/--
If a polynomial representation vanishes identically on an infinite field `𝔽`, then every
coefficient vanishes.
-/
theorem zero_polynomial_coeffs_eq_zero
    {𝔽 : Type*} [Field 𝔽] [Infinite 𝔽]
    (m : ℕ)
    (a : ℕ → 𝔽)
    (h_zero : ∀ z : 𝔽, ∑ k ∈ Finset.range (m + 1), a k * z ^ k = 0) :
    ∀ k ≤ m, a k = 0 := by
  let P : 𝔽[X] := ∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k
  have hP_eval : ∀ z : 𝔽, P.eval z = 0 := by
    intro z
    have h_sum : P.eval z = ∑ k ∈ Finset.range (m + 1), a k * z ^ k := by
      change (Polynomial.evalRingHom z)
        (∑ k ∈ Finset.range (m + 1), Polynomial.C (a k) * Polynomial.X ^ k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [h_sum, h_zero z]
  have hP_zero : P = 0 := by
    apply Polynomial.funext
    intro z
    rw [hP_eval z, Polynomial.eval_zero]
  intro k hk
  have h_coeff : P.coeff k = 0 := by
    rw [hP_zero, Polynomial.coeff_zero]
  have h_coeff_eq : P.coeff k = a k := by
    change (Polynomial.lcoeff 𝔽 k)
      (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * Polynomial.X ^ j) = a k
    rw [map_sum, Finset.sum_eq_single k]
    · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro j _ hjk
      have hne : k ≠ j := Ne.symm hjk
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_not
  rw [← h_coeff_eq, h_coeff]

/--
Uniqueness of coefficients for two polynomial representations of the same function over an
infinite field `𝔽`, assuming `m ≤ n`.
-/
theorem polynomial_coeffs_unique
    {𝔽 : Type*} [Field 𝔽] [Infinite 𝔽]
    {m n : ℕ}
    (h_le : m ≤ n)
    (a b : ℕ → 𝔽)
    (h_eq : ∀ z : 𝔽,
      ∑ k ∈ Finset.range (m + 1), a k * z ^ k = ∑ k ∈ Finset.range (n + 1), b k * z ^ k) :
    (∀ k ≤ m, a k = b k) ∧ (∀ k, m < k → k ≤ n → b k = 0) := by
  let c : ℕ → 𝔽 := fun k => (if k ≤ m then a k else 0) - b k
  have hc_zero : ∀ z : 𝔽, ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0 := by
    intro z
    have h_pad := sum_range_pad h_le a z
    have h_diff :
        ∑ k ∈ Finset.range (n + 1), ((if k ≤ m then a k else 0) - b k) * z ^ k =
          (∑ k ∈ Finset.range (n + 1), (if k ≤ m then a k else 0) * z ^ k) -
          (∑ k ∈ Finset.range (n + 1), b k * z ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    change ∑ k ∈ Finset.range (n + 1), ((if k ≤ m then a k else 0) - b k) * z ^ k = 0
    rw [h_diff, ← h_pad, h_eq z, sub_self]
  have hc := zero_polynomial_coeffs_eq_zero n c hc_zero
  constructor
  · intro k hk
    have hk_le_n : k ≤ n := le_trans hk h_le
    have hck : c k = 0 := hc k hk_le_n
    simp only [c, hk, ↓reduceIte] at hck
    exact sub_eq_zero.mp hck
  · intro k hkm hkn
    have hnot : ¬ k ≤ m := not_le.mpr hkm
    have hck : c k = 0 := hc k hkn
    simp only [c, hnot, ↓reduceIte, zero_sub, neg_eq_zero] at hck
    exact hck

/--
Specialization of `zero_polynomial_coeffs_eq_zero` to `ℝ`.
-/
theorem zero_polynomial_coeffs_eq_zero_real
    (m : ℕ)
    (a : ℕ → ℝ)
    (h_zero : ∀ x : ℝ, ∑ k ∈ Finset.range (m + 1), a k * x ^ k = 0) :
    ∀ k ≤ m, a k = 0 :=
  zero_polynomial_coeffs_eq_zero m a h_zero

/--
Specialization of `zero_polynomial_coeffs_eq_zero` to `ℂ`.
-/
theorem zero_polynomial_coeffs_eq_zero_complex
    (m : ℕ)
    (a : ℕ → ℂ)
    (h_zero : ∀ z : ℂ, ∑ k ∈ Finset.range (m + 1), a k * z ^ k = 0) :
    ∀ k ≤ m, a k = 0 :=
  zero_polynomial_coeffs_eq_zero m a h_zero

end Proposition2

section Proposition3

/--
For every `m : ℕ`, the polynomial subspace `𝒫_m(𝔽)` is finite-dimensional over `𝔽`.
-/
theorem boundedPolynomialSubspace_finiteDimensional (𝔽 : Type*) [Field 𝔽] (m : ℕ) :
    Module.Finite 𝔽 (boundedPolynomialSubspace 𝔽 m) := by
  unfold boundedPolynomialSubspace
  exact Module.Finite.span_of_finite 𝔽 (Set.Finite.image (monomialFn 𝔽) (Finset.finite_toSet _))

/--
Over an infinite field `𝔽`, no finite set of polynomial functions spans `𝒫(𝔽)`.
-/
theorem polynomialSubspace_not_finiteDimensional (𝔽 : Type*) [Field 𝔽] [Infinite 𝔽] :
    ¬ Module.Finite 𝔽 (polynomialSubspace 𝔽) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  -- Map the finite generating set `s` into `𝔽 → 𝔽`.
  have h_deg_bound : ∀ t : Finset (polynomialSubspace 𝔽),
      ∃ M : ℕ, ∀ p ∈ t, p.val ∈ boundedPolynomialSubspace 𝔽 M := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨0, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
    | @insert q u _ ih =>
      obtain ⟨M₁, hM₁⟩ := ih
      obtain ⟨m, a, ha⟩ := q.property
      refine ⟨max M₁ m, ?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp_u
      · rw [mem_boundedPolynomialSubspace_iff]
        refine ⟨fun k => if k ≤ m then a k else 0, ?_⟩
        intro z
        rw [ha z]
        exact sum_range_pad (le_max_right M₁ m) a z
      · have hp_M₁ := hM₁ p hp_u
        rw [mem_boundedPolynomialSubspace_iff] at hp_M₁ ⊢
        obtain ⟨b, hb⟩ := hp_M₁
        refine ⟨fun k => if k ≤ M₁ then b k else 0, ?_⟩
        intro z
        rw [hb z]
        exact sum_range_pad (le_max_left M₁ m) b z
  obtain ⟨M, hM⟩ := h_deg_bound s
  -- Every element of `polynomialSubspace 𝔽` would then lie in `𝒫_M(𝔽)`.
  have h_all_mem : ∀ p : polynomialSubspace 𝔽, p.val ∈ boundedPolynomialSubspace 𝔽 M := by
    intro p
    have hp_top : p ∈ (⊤ : Submodule 𝔽 (polynomialSubspace 𝔽)) := Submodule.mem_top
    rw [← hs] at hp_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp_top
    · intro q hq
      exact hM q (Finset.mem_coe.mp hq)
    · exact Submodule.zero_mem _
    · intro q r _ _ hq hr
      exact Submodule.add_mem _ hq hr
    · intro c q _ hq
      exact Submodule.smul_mem _ c hq
  -- Derive a contradiction using the monomial `z ↦ z^(M + 1)`.
  let q : polynomialSubspace 𝔽 := ⟨monomialFn 𝔽 (M + 1), monomialFn_mem_polynomialSubspace (M + 1)⟩
  have hq_mem : monomialFn 𝔽 (M + 1) ∈ boundedPolynomialSubspace 𝔽 M := h_all_mem q
  rw [mem_boundedPolynomialSubspace_iff] at hq_mem
  obtain ⟨b, hb⟩ := hq_mem
  have h_eq : ∀ z : 𝔽,
      ∑ k ∈ Finset.range (M + 1), b k * z ^ k =
        ∑ k ∈ Finset.range (M + 1 + 1), (if k = M + 1 then (1 : 𝔽) else 0) * z ^ k := by
    intro z
    rw [← hb z, Finset.sum_eq_single (M + 1)]
    · simp [monomialFn]
    · intro k _ hk
      simp [hk]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (M + 1))) hnot
  have h_uniq := polynomial_coeffs_unique (Nat.le_succ M) b
    (fun k => if k = M + 1 then (1 : 𝔽) else 0) h_eq
  have h_contra := h_uniq.2 (M + 1) (Nat.lt_succ_self M) le_rfl
  simp at h_contra

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `𝒫_2(ℝ) ⊆ 𝒫(ℝ)` contains a non-zero polynomial function `p(x) = 1 + x^2`
satisfying `p(0) = 1 ≠ 0`.
-/
lemma polynomialSubspace_witness_real :
    ∃ p : ℝ → ℝ,
      p ∈ boundedPolynomialSubspace ℝ 2 ∧
      p ∈ polynomialSubspace ℝ ∧
      p 0 = 1 ∧
      p 0 ≠ 0 := by
  refine ⟨fun x => 1 + x ^ 2, ?_, ?_, by norm_num, by norm_num⟩
  · rw [mem_boundedPolynomialSubspace_iff]
    refine ⟨fun k => if k = 0 then 1 else if k = 2 then 1 else 0, ?_⟩
    intro x
    simp [Finset.sum_range_succ]
  · refine boundedPolynomialSubspace_le_polynomialSubspace ℝ 2 ?_
    rw [mem_boundedPolynomialSubspace_iff]
    refine ⟨fun k => if k = 0 then 1 else if k = 2 then 1 else 0, ?_⟩
    intro x
    simp [Finset.sum_range_succ]

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.mem_polynomialFunctionSet_iff_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_polynomialFunctionSet_iff_eval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.monomialFn_mem_polynomialSubspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monomialFn_mem_polynomialSubspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.boundedPolynomialSubspace_le_polynomialSubspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedPolynomialSubspace_le_polynomialSubspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.mem_boundedPolynomialSubspace_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_boundedPolynomialSubspace_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.zero_polynomial_coeffs_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_coeffs_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.polynomial_coeffs_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_coeffs_unique

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.zero_polynomial_coeffs_eq_zero_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_coeffs_eq_zero_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.zero_polynomial_coeffs_eq_zero_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_coeffs_eq_zero_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.boundedPolynomialSubspace_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundedPolynomialSubspace_finiteDimensional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.polynomialSubspace_not_finiteDimensional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomialSubspace_not_finiteDimensional

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.polynomialSubspace_witness_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomialSubspace_witness_real

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
