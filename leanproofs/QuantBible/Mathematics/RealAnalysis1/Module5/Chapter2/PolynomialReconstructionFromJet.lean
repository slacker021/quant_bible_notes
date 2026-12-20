-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Polynomial Reconstruction from Jet Coordinates
# Markdown Proof: [[Proof of Polynomial Reconstruction from Jet Coordinates]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  `n : ℕ` is the degree bound, `x₀ : ℝ` is the base point, and `α : ℕ → ℝ`
  supplies the prescribed jet coordinates `α 0, …, α n`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Explicit Definitions and Helpers
/--
The Taylor polynomial of degree at most `n` centered at `x₀` with prescribed
jet coordinates `α k = P^{(k)}(x₀)` for `0 ≤ k ≤ n`.
-/
noncomputable def taylorPoly (n : ℕ) (x₀ : ℝ) (α : ℕ → ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (α j / (j.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ j

-- Zone 4: Internal Helper Lemmas
private lemma iteratedDeriv_sub_pow (k j : ℕ) (x₀ : ℝ) :
    iteratedDeriv k (fun x : ℝ => (x - x₀) ^ j) =
      fun x : ℝ => (Nat.descFactorial j k : ℝ) * (x - x₀) ^ (j - k) := by
  induction k with
  | zero =>
    ext x
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    by_cases h : k < j
    · have h_sub : HasDerivAt (fun y : ℝ => y - x₀) 1 x :=
        (hasDerivAt_id x).sub_const x₀
      have h_pow : HasDerivAt (fun y : ℝ => (y - x₀) ^ (j - k))
          (((j - k : ℕ) : ℝ) * (x - x₀) ^ (j - k - 1) * 1) x :=
        hasDerivAt_pow (j - k) (x - x₀) |>.comp x h_sub
      have h_mul : HasDerivAt
          (fun y : ℝ => (Nat.descFactorial j k : ℝ) * (y - x₀) ^ (j - k))
          ((Nat.descFactorial j k : ℝ) * (((j - k : ℕ) : ℝ) * (x - x₀) ^ (j - k - 1) * 1)) x :=
        h_pow.const_mul (Nat.descFactorial j k : ℝ)
      rw [h_mul.deriv]
      have h_sub_nat : j - k - 1 = j - (k + 1) := by omega
      rw [h_sub_nat, Nat.descFactorial_succ]
      push_cast
      ring
    · have h_le : j ≤ k := Nat.le_of_not_lt h
      by_cases h_eq : j = k
      · subst h_eq
        simp
      · have h_lt : j < k := Nat.lt_of_le_of_ne h_le h_eq
        have h_desc0 : Nat.descFactorial j k = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr h_lt
        simp [h_desc0]

private lemma iteratedDeriv_sub_pow_at (k j : ℕ) (x₀ : ℝ) :
    iteratedDeriv k (fun x : ℝ => (x - x₀) ^ j) x₀ =
      if k = j then (j.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_sub_pow]
  by_cases h : k = j
  · subst h
    simp [Nat.descFactorial_self]
  · rw [ite_eq_right h]
    by_cases hlt : k < j
    · have hsub : j - k ≠ 0 := by omega
      simp [zero_pow hsub]
    · have hgt : j < k := by omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

private lemma iteratedDeriv_polynomial_eval (k : ℕ) (P : Polynomial ℝ) (x₀ : ℝ) :
    iteratedDeriv k (fun x : ℝ => P.eval x) x₀ = (Polynomial.derivative^[k] P).eval x₀ := by
  induction k generalizing P with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have h_deriv : deriv (fun x : ℝ => P.eval x) = fun x : ℝ => P.derivative.eval x := by
      ext x
      exact (P.hasDerivAt x).deriv
    rw [h_deriv, ih, Function.iterate_succ_apply]

private lemma eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero
    (n : ℕ) (x₀ : ℝ) (R : Polynomial ℝ)
    (hdeg : R.natDegree ≤ n)
    (hjet : ∀ k ≤ n, iteratedDeriv k (fun x : ℝ => R.eval x) x₀ = 0) :
    R = 0 := by
  induction n generalizing R with
  | zero =>
    have h_eval : R.eval x₀ = 0 := by
      simpa [iteratedDeriv_zero] using hjet 0 (le_refl 0)
    have h_const : R = Polynomial.C (R.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [h_const] at h_eval ⊢
    simpa using h_eval
  | succ n ih =>
    have hdeg_deriv : R.derivative.natDegree ≤ n :=
      le_trans (Polynomial.natDegree_derivative_le R) (Nat.sub_le_of_le_add hdeg)
    have hjet_deriv : ∀ k ≤ n, iteratedDeriv k (fun x : ℝ => R.derivative.eval x) x₀ = 0 := by
      intro k hk
      have h1 := iteratedDeriv_polynomial_eval k R.derivative x₀
      have h2 := iteratedDeriv_polynomial_eval (k + 1) R x₀
      rw [h1, ← Function.iterate_succ_apply, ← h2]
      exact hjet (k + 1) (Nat.succ_le_succ hk)
    have h_deriv_zero : R.derivative = 0 := ih R.derivative hdeg_deriv hjet_deriv
    have h_const : R = Polynomial.C (R.coeff 0) := by
      have h_deg0 : R.natDegree = 0 := by
        simpa [h_deriv_zero] using (Polynomial.derivative_eq_zero.mp h_deriv_zero)
      exact Polynomial.eq_C_of_natDegree_eq_zero h_deg0
    have h_eval : R.eval x₀ = 0 := by
      simpa [iteratedDeriv_zero] using hjet 0 (Nat.zero_le (n + 1))
    rw [h_const] at h_eval ⊢
    simpa using h_eval

private lemma taylorPoly_natDegree_le (n : ℕ) (x₀ : ℝ) (α : ℕ → ℝ) :
    (taylorPoly n x₀ α).natDegree ≤ n := by
  unfold taylorPoly
  suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ n) →
      (∑ j ∈ s,
        Polynomial.C (α j / (j.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ j).natDegree
        ≤ n by
    exact h (Finset.range (n + 1)) fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  intro s
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro j t hjt ih hs
  rw [Finset.sum_insert hjt]
  have hj_le : j ≤ n := hs j (Finset.mem_insert_self j t)
  have ht_le :
      (∑ i ∈ t,
        Polynomial.C (α i / (i.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ i).natDegree
        ≤ n :=
    ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ht_le)
  have h_pow : ((Polynomial.X - Polynomial.C x₀) ^ j).natDegree ≤ j := by
    calc ((Polynomial.X - Polynomial.C x₀) ^ j).natDegree
        ≤ j * (Polynomial.X - Polynomial.C x₀).natDegree := Polynomial.natDegree_pow_le
      _ = j * 1 := by simp
      _ = j := mul_one j
  have h_cmul :
      (Polynomial.C (α j / (j.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ j).natDegree ≤
        ((Polynomial.X - Polynomial.C x₀) ^ j).natDegree :=
    le_trans Polynomial.natDegree_mul_le (by simp)
  exact le_trans h_cmul (le_trans h_pow hj_le)

private lemma poly_contDiff (P : Polynomial ℝ) (k : ℕ) :
    ContDiff ℝ k (fun x : ℝ => P.eval x) := by
  refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun n a => ?_)
  · simpa [Polynomial.eval_add] using hp.add hq
  · simpa [Polynomial.eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma taylorPoly_jet (n : ℕ) (x₀ : ℝ) (α : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (fun x : ℝ => (taylorPoly n x₀ α).eval x) x₀ = α k := by
  have h_fun : (fun x : ℝ => (taylorPoly n x₀ α).eval x) =
      ∑ j ∈ Finset.range (n + 1),
        fun x : ℝ => (α j / (j.factorial : ℝ)) * (x - x₀) ^ j := by
    ext x
    unfold taylorPoly
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Finset.sum_apply, Polynomial.coe_evalRingHom]
  rw [h_fun]
  have h_sum : iteratedDeriv k
      (∑ j ∈ Finset.range (n + 1),
        fun x : ℝ => (α j / (j.factorial : ℝ)) * (x - x₀) ^ j) x₀ =
      ∑ j ∈ Finset.range (n + 1),
        iteratedDeriv k (fun x : ℝ => (α j / (j.factorial : ℝ)) * (x - x₀) ^ j) x₀ := by
    apply iteratedDeriv_sum
    intro j _
    exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).contDiffAt
  rw [h_sum]
  have h_terms : ∀ j ∈ Finset.range (n + 1),
      iteratedDeriv k (fun x : ℝ => (α j / (j.factorial : ℝ)) * (x - x₀) ^ j) x₀ =
        if k = j then α j else 0 := by
    intro j _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_pow_at]
    by_cases hkj : k = j
    · subst hkj
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp [div_mul_cancel₀ _ hfac]
    · simp [hkj]
  rw [Finset.sum_congr rfl h_terms]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Existence and uniqueness of a real polynomial of degree at most `n` with
prescribed jet coordinates `iteratedDeriv k P.eval x₀ = α k` for all `k ≤ n`.
-/
theorem existsUnique_polynomial_of_jet
    (n : ℕ) (x₀ : ℝ) (α : ℕ → ℝ) :
    ∃! P : Polynomial ℝ,
      P.natDegree ≤ n ∧
      ∀ k ≤ n, iteratedDeriv k (fun x : ℝ => P.eval x) x₀ = α k := by
  refine ⟨taylorPoly n x₀ α,
    ⟨taylorPoly_natDegree_le n x₀ α, fun k hk => taylorPoly_jet n x₀ α k hk⟩, ?_⟩
  intro P ⟨hP_deg, hP_jet⟩
  have h_sub_deg : (P - taylorPoly n x₀ α).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le P (taylorPoly n x₀ α))
      (max_le hP_deg (taylorPoly_natDegree_le n x₀ α))
  have h_sub_jet : ∀ k ≤ n,
      iteratedDeriv k (fun x : ℝ => (P - taylorPoly n x₀ α).eval x) x₀ = 0 := by
    intro k hk
    have h_eq : (fun x : ℝ => (P - taylorPoly n x₀ α).eval x) =
        (fun x : ℝ => P.eval x) - (fun x : ℝ => (taylorPoly n x₀ α).eval x) := by
      ext x
      simp
    rw [h_eq, iteratedDeriv_sub]
    · rw [hP_jet k hk, taylorPoly_jet n x₀ α k hk, sub_self]
    · exact (poly_contDiff P k).contDiffAt
    · exact (poly_contDiff (taylorPoly n x₀ α) k).contDiffAt
  exact sub_eq_zero.mp (eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero n x₀ _ h_sub_deg h_sub_jet)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `existsUnique_polynomial_of_jet` is satisfied by a concrete
non-constant polynomial (`n = 2`, `x₀ = 0`, `α = fun k => if k = 2 then 2 else 0`,
uniquely reconstructed as `X ^ 2`).
-/
lemma polynomial_reconstruction_witness :
    ∃ (P : Polynomial ℝ),
      P.natDegree ≤ 2 ∧
      (∀ k ≤ 2, iteratedDeriv k (fun x : ℝ => P.eval x) 0 = if k = 2 then 2 else 0) ∧
      P.eval 1 ≠ P.eval 0 := by
  refine ⟨Polynomial.X ^ 2, ?_, ?_, ?_⟩
  · simp [Polynomial.natDegree_pow]
  · intro k hk
    have h_eq : (fun x : ℝ => (Polynomial.X ^ 2 : Polynomial ℝ).eval x) =
        fun x : ℝ => (x - 0) ^ 2 := by
      ext x; simp
    rw [h_eq, iteratedDeriv_sub_pow_at]
    norm_num
  · simp

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.existsUnique_polynomial_of_jet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existsUnique_polynomial_of_jet

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.polynomial_reconstruction_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_reconstruction_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
