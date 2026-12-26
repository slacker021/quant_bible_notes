-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 3
# Target: Theorem: Bernstein Basis of Polynomial Spaces
# Markdown Proof: [[Proof of the Bernstein Basis of Polynomial Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2;
  standard Bernstein basis construction.
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field F in {R, C} is generalized to any `[Field F] [CharZero F]`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[CharZero F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3

open Polynomial

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the unnormalized Bernstein polynomial $p_k(x) = x^k (1 - x)^{m - k}$
over a field $F$ for degree bound $m \in \mathbb{N}$ and index $k \in \{0, \dots, m\}$.

**Reference:** Standard Bernstein basis construction, unnormalized factor.
-/
noncomputable def bernsteinUnnorm (F : Type*) [Field F] (m : ℕ) (k : Fin (m + 1)) : F[X] :=
  X ^ (k : ℕ) * (1 - X) ^ (m - (k : ℕ))

/--
Defines the normalized Bernstein basis polynomial
$B_{k,m}(x) = \binom{m}{k} x^k (1 - x)^{m - k}$ over a field $F$.

**Reference:** Bernstein, S. N., *Démonstration du théorème de Weierstrass fondée sur le
calcul des probabilités*, 1912.
-/
noncomputable def bernsteinPoly (F : Type*) [Field F] (m : ℕ) (k : Fin (m + 1)) : F[X] :=
  (Nat.choose m (k : ℕ) : F) • bernsteinUnnorm F m k

/--
Verifies that for $m = 0$, the unique unnormalized Bernstein polynomial equals the
constant polynomial $1$.
-/
lemma bernstein_unnorm_zero_bridge (F : Type*) [Field F] :
    bernsteinUnnorm F 0 0 = 1 := by
  simp [bernsteinUnnorm]

/--
Verifies that for $m = 0$, the unique normalized Bernstein polynomial equals the
constant polynomial $1$.
-/
lemma bernstein_poly_zero_bridge (F : Type*) [Field F] :
    bernsteinPoly F 0 0 = 1 := by
  simp [bernsteinPoly, bernstein_unnorm_zero_bridge]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the unnormalized Bernstein polynomial $p_k$ has degree at most $m$,
so it belongs to $\mathcal{P}_m(F)$.
-/
private lemma bernstein_unnorm_mem_degreeLE (F : Type*) [Field F] (m : ℕ) (k : Fin (m + 1)) :
    bernsteinUnnorm F m k ∈ Polynomial.degreeLE F m := by
  rw [Polynomial.mem_degreeLE]
  unfold bernsteinUnnorm
  have h1 : (X ^ (k : ℕ) : F[X]).natDegree ≤ (k : ℕ) := Polynomial.natDegree_X_pow_le _
  have h2 : ((1 - X : F[X]) ^ (m - (k : ℕ))).natDegree ≤ m - (k : ℕ) := by
    calc
      ((1 - X : F[X]) ^ (m - (k : ℕ))).natDegree
          ≤ (m - (k : ℕ)) * (1 - X : F[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (m - (k : ℕ)) * 1 := by
          gcongr
          calc
            (1 - X : F[X]).natDegree ≤ max (1 : F[X]).natDegree (X : F[X]).natDegree :=
              Polynomial.natDegree_sub_le 1 X
            _ = 1 := by simp
      _ = m - (k : ℕ) := Nat.mul_one _
  calc
    (X ^ (k : ℕ) * (1 - X) ^ (m - (k : ℕ)) : F[X]).degree
        ≤ ((X ^ (k : ℕ) * (1 - X) ^ (m - (k : ℕ)) : F[X]).natDegree : WithBot ℕ) :=
          Polynomial.degree_le_natDegree
    _ ≤ (((X ^ (k : ℕ) : F[X]).natDegree +
          ((1 - X : F[X]) ^ (m - (k : ℕ))).natDegree : ℕ) : WithBot ℕ) := by
          exact_mod_cast Polynomial.natDegree_mul_le
    _ ≤ (((k : ℕ) + (m - (k : ℕ)) : ℕ) : WithBot ℕ) := by
          exact_mod_cast Nat.add_le_add h1 h2
    _ = (m : WithBot ℕ) := by
          congr 1
          exact Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)

/--
Computes the coefficient of $x^r$ in $p_k(x) = x^k (1 - x)^{m - k}$ for $k = r$ and $k > r$.
-/
private lemma coeff_bernstein_unnorm_self (F : Type*) [Field F] (m : ℕ) (r : Fin (m + 1)) :
    (bernsteinUnnorm F m r).coeff (r : ℕ) = 1 := by
  unfold bernsteinUnnorm
  rw [Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma coeff_bernstein_unnorm_lt (F : Type*) [Field F] (m : ℕ)
    (k r : Fin (m + 1)) (h_lt : r < k) :
    (bernsteinUnnorm F m k).coeff (r : ℕ) = 0 := by
  unfold bernsteinUnnorm
  rw [Polynomial.coeff_X_pow_mul']
  have h_not_le : ¬ ((k : ℕ) ≤ (r : ℕ)) := Nat.not_le_of_gt h_lt
  simp [h_not_le]

/--
Establishes linear independence of the unnormalized Bernstein polynomials
$p_0, \dots, p_m$ in $F[X]$ by minimal-index coefficient extraction.
-/
private lemma bernstein_unnorm_linearIndependent (F : Type*) [Field F] (m : ℕ) :
    LinearIndependent F (bernsteinUnnorm F m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra h_ne
  push Not at h_ne
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => c k ≠ 0)
  have hS_nonempty : S.Nonempty := by
    rcases h_ne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let r : Fin (m + 1) := S.min' hS_nonempty
  have hr_mem : r ∈ S := Finset.min'_mem S hS_nonempty
  have h_cr_ne : c r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  -- Extract the coefficient of x^r from the vanishing linear combination.
  have h_coeff_zero : (∑ k : Fin (m + 1), c k • bernsteinUnnorm F m k).coeff (r : ℕ) = 0 := by
    rw [hc, Polynomial.coeff_zero]
  have h_coeff_eq :
      (∑ k : Fin (m + 1), c k • bernsteinUnnorm F m k).coeff (r : ℕ) = c r := by
    rw [show (∑ k : Fin (m + 1), c k • bernsteinUnnorm F m k).coeff (r : ℕ) =
        ∑ k : Fin (m + 1), (c k • bernsteinUnnorm F m k).coeff (r : ℕ) from
        map_sum (Polynomial.lcoeff F (r : ℕ)) _ _]
    rw [Finset.sum_eq_single r]
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_bernstein_unnorm_self, mul_one]
    · intro k _ hk_ne
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hk_ne with h_lt | h_gt
      · have h_ck_zero : c k = 0 := by
          by_contra h_ck_ne
          have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h_ck_ne⟩
          have hr_le : r ≤ k := Finset.min'_le S k hk_mem
          exact not_le_of_gt h_lt hr_le
        rw [h_ck_zero, zero_mul]
      · rw [coeff_bernstein_unnorm_lt F m k r h_gt, mul_zero]
    · intro hr_not_univ
      exact absurd (Finset.mem_univ r) hr_not_univ
  exact h_cr_ne (h_coeff_eq.symm.trans h_coeff_zero)

-- Zone 5: Primary Target Theorem
/--
Establishes that the normalized Bernstein polynomials
$B_{k,m}(x) = \binom{m}{k} x^k (1 - x)^{m - k}$ ($k = 0, \dots, m$)
all lie in $\mathcal{P}_m(F)$ and are linearly independent over $F$.
-/
theorem bernstein_poly_mem_and_linearIndependent
    (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    (∀ k : Fin (m + 1), bernsteinPoly F m k ∈ Polynomial.degreeLE F m) ∧
    LinearIndependent F (bernsteinPoly F m) := by
  constructor
  · intro k
    unfold bernsteinPoly
    exact Submodule.smul_mem _ _ (bernstein_unnorm_mem_degreeLE F m k)
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Milestone 1: Rewrite the linear combination in terms of the unnormalized family.
    have h_unnorm_sum :
        ∑ k : Fin (m + 1), (c k * (Nat.choose m (k : ℕ) : F)) • bernsteinUnnorm F m k = 0 := by
      have h_eq :
          (∑ k : Fin (m + 1), (c k * (Nat.choose m (k : ℕ) : F)) • bernsteinUnnorm F m k) =
          ∑ k : Fin (m + 1), c k • bernsteinPoly F m k := by
        apply Finset.sum_congr rfl
        intro k _
        unfold bernsteinPoly
        rw [mul_smul]
      rw [h_eq, hc]
    -- Milestone 2: Apply linear independence of the unnormalized Bernstein polynomials.
    have h_li := bernstein_unnorm_linearIndependent F m
    rw [Fintype.linearIndependent_iff] at h_li
    have h_prod_zero := h_li (fun k => c k * (Nat.choose m (k : ℕ) : F)) h_unnorm_sum
    -- Milestone 3: Cancel the strictly positive (hence nonzero in char 0) binomial coefficients.
    intro k
    have h_choose_pos : 0 < Nat.choose m (k : ℕ) := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    have h_choose_ne : (Nat.choose m (k : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt h_choose_pos)
    exact (mul_eq_zero.mp (h_prod_zero k)).resolve_right h_choose_ne

/--
Establishes that the normalized Bernstein polynomials $B_{0,m}, \dots, B_{m,m}$
form a basis of the finite-dimensional polynomial space $\mathcal{P}_m(F)$.
-/
theorem bernstein_basis_polynomials
    (F : Type*) [Field F] [CharZero F] (m : ℕ) :
    ∃ b : Module.Basis (Fin (m + 1)) F (Polynomial.degreeLE F m),
      ∀ k : Fin (m + 1), (b k : F[X]) = bernsteinPoly F m k := by
  have h_mem_li := bernstein_poly_mem_and_linearIndependent F m
  let v : Fin (m + 1) → Polynomial.degreeLE F m :=
    fun k => ⟨bernsteinPoly F m k, h_mem_li.1 k⟩
  have h_li_sub : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_val : ∑ k : Fin (m + 1), c k • bernsteinPoly F m k = 0 := by
      have := congrArg Subtype.val hc
      simpa [v] using this
    exact (Fintype.linearIndependent_iff.mp h_mem_li.2) c h_val
  -- Show each unnormalized polynomial lies in the span of `v`.
  have h_unnorm_mem_span : ∀ k : Fin (m + 1),
      (⟨bernsteinUnnorm F m k, bernstein_unnorm_mem_degreeLE F m k⟩ : Polynomial.degreeLE F m) ∈
        Submodule.span F (Set.range v) := by
    intro k
    have h_choose_pos : 0 < Nat.choose m (k : ℕ) := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
    have h_choose_ne : (Nat.choose m (k : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt h_choose_pos)
    have h_eq :
        (⟨bernsteinUnnorm F m k, bernstein_unnorm_mem_degreeLE F m k⟩ : Polynomial.degreeLE F m) =
        (Nat.choose m (k : ℕ) : F)⁻¹ • v k := by
      apply Subtype.ext
      change bernsteinUnnorm F m k =
        (Nat.choose m (k : ℕ) : F)⁻¹ • ((Nat.choose m (k : ℕ) : F) • bernsteinUnnorm F m k)
      rw [smul_smul, inv_mul_cancel₀ h_choose_ne, one_smul]
    rw [h_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Downward induction on the lowest potentially nonzero coefficient index.
  have h_span_aux : ∀ d : ℕ, d ≤ m + 1 → ∀ p : Polynomial.degreeLE F m,
      (∀ j : ℕ, j < m + 1 - d → (p : F[X]).coeff j = 0) →
      p ∈ Submodule.span F (Set.range v) := by
    intro d
    induction d with
    | zero =>
      intro _ p hp
      have h_zero : p = 0 := by
        ext j
        change (p : F[X]).coeff j = 0
        by_cases hj : j ≤ m
        · exact hp j (by omega)
        · have hp_deg : (p : F[X]).degree ≤ m := Polynomial.mem_degreeLE.mp p.property
          exact Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hp_deg (by exact_mod_cast Nat.lt_of_not_ge hj))
      rw [h_zero]
      exact Submodule.zero_mem _
    | succ d ih =>
      intro hd p hp
      let r : ℕ := m - d
      have hr_lt : r < m + 1 := by omega
      have hr_eq : m + 1 - (d + 1) = r := by omega
      let c : F := (p : F[X]).coeff r
      let u : Polynomial.degreeLE F m :=
        ⟨bernsteinUnnorm F m ⟨r, hr_lt⟩, bernstein_unnorm_mem_degreeLE F m ⟨r, hr_lt⟩⟩
      let q : Polynomial.degreeLE F m := p - c • u
      have hq_mem : q ∈ Submodule.span F (Set.range v) := by
        apply ih (by omega) q
        intro j hj
        have hj_eq : j < r + 1 := by omega
        change ((p : F[X]) - c • bernsteinUnnorm F m ⟨r, hr_lt⟩).coeff j = 0
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_eq) with hj_lt | hj_r
        · have hpj : (p : F[X]).coeff j = 0 := hp j (by omega)
          have huj : (bernsteinUnnorm F m ⟨r, hr_lt⟩).coeff j = 0 :=
            coeff_bernstein_unnorm_lt F m ⟨r, hr_lt⟩ ⟨j, by omega⟩ (by exact hj_lt)
          rw [hpj, huj, mul_zero, sub_zero]
        · subst hj_r
          rw [coeff_bernstein_unnorm_self F m ⟨r, hr_lt⟩, mul_one, sub_self]
      have hp_eq : p = q + c • u := by
        simp [q]
      rw [hp_eq]
      exact Submodule.add_mem _ hq_mem (Submodule.smul_mem _ c (h_unnorm_mem_span ⟨r, hr_lt⟩))
  have h_span : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro p _
    exact h_span_aux (m + 1) le_rfl p (fun j hj => by omega)
  refine ⟨Module.Basis.mk h_li_sub h_span, ?_⟩
  intro k
  simp [Module.Basis.mk_apply, v]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the non-degenerate witness $m = 2$ over $\mathbb{R}$, verifying that
$B_{0,2}, B_{1,2}, B_{2,2}$ form a basis of $\mathcal{P}_2(\mathbb{R})$ and that
the basis elements are pairwise distinct.
-/
lemma bernstein_basis_polynomials_witness :
    ∃ (b : Module.Basis (Fin 3) ℝ (Polynomial.degreeLE ℝ 2)),
      (∀ k : Fin 3, (b k : ℝ[X]) = bernsteinPoly ℝ 2 k) ∧
      (b 0 : ℝ[X]) ≠ (b 1 : ℝ[X]) := by
  rcases bernstein_basis_polynomials ℝ 2 with ⟨b, hb⟩
  refine ⟨b, hb, ?_⟩
  intro h_eq
  have h_eval := congrArg (Polynomial.eval (0 : ℝ)) h_eq
  rw [hb 0, hb 1] at h_eval
  simp [bernsteinPoly, bernsteinUnnorm, Polynomial.smul_eq_C_mul] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.bernstein_unnorm_zero_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_unnorm_zero_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.bernstein_poly_zero_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_poly_zero_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.bernstein_poly_mem_and_linearIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_poly_mem_and_linearIndependent

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.bernstein_basis_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_basis_polynomials

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.bernstein_basis_polynomials_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_basis_polynomials_witness

end QuantBible.LinearAnalysis1.Module2.Chapter3
