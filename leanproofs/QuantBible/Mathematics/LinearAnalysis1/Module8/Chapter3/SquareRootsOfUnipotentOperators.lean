-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 3
# Target: Theorem: Existence of Square Roots of Unipotent Operators via Binomial Expansion
# Markdown Proof:
  [[Proof of Existence of Square Roots of Unipotent Operators via Binomial Expansion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 8B.5
# Signature Fidelity Note: The theorem is formalized over an arbitrary field `𝔽` of
  characteristic zero (`[Field 𝔽] [CharZero 𝔽]`), which generalizes `𝔽 ∈ {ℝ, ℂ}`, and an
  arbitrary (not necessarily finite-dimensional) `𝔽`-vector space `V`
  (`[AddCommGroup V] [Module 𝔽 V]`). Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3

open scoped BigOperators
open Polynomial

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Generalized binomial coefficient `binom(x, k) = x(x - 1)⋯(x - k + 1) / k!` over a
characteristic-zero field `𝔽`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8.
-/
noncomputable def genBinom {𝔽 : Type*} [Field 𝔽] (x : 𝔽) (k : ℕ) : 𝔽 :=
  (∏ i ∈ Finset.range k, (x - (i : 𝔽))) / (Nat.factorial k : 𝔽)

/--
Verifies that `genBinom x 0` equals `1`.
-/
lemma genBinom_zero {𝔽 : Type*} [Field 𝔽] (x : 𝔽) :
    genBinom x 0 = 1 := by
  simp [genBinom]

/--
Verifies that `genBinom x 1` equals `x`.
-/
lemma genBinom_one {𝔽 : Type*} [Field 𝔽] (x : 𝔽) :
    genBinom x 1 = x := by
  simp [genBinom]

/--
Verifies that `genBinom (n : 𝔽) k` agrees with the ordinary binomial coefficient
`(Nat.choose n k : 𝔽)` over any characteristic-zero field.
-/
lemma genBinom_natCast {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] (n k : ℕ) :
    genBinom (n : 𝔽) k = (Nat.choose n k : 𝔽) := by
  unfold genBinom
  have h_fac_ne : (Nat.factorial k : 𝔽) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_eq_iff h_fac_ne]
  clear h_fac_ne
  have h_desc : (∏ i ∈ Finset.range k, ((n : 𝔽) - (i : 𝔽))) = (Nat.descFactorial n k : 𝔽) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      push_cast
      by_cases hk : k ≤ n
      · rw [Nat.cast_sub hk]
        ring
      · have h_zero : Nat.descFactorial n k = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
        simp [h_zero]
  rw [h_desc, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/--
Generalized binomial polynomial `binom(X, k) ∈ 𝔽[X]`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8.
-/
noncomputable def genBinomPoly (𝔽 : Type*) [Field 𝔽] (k : ℕ) : Polynomial 𝔽 :=
  C ((Nat.factorial k : 𝔽)⁻¹) * ∏ i ∈ Finset.range k, (X - C (i : 𝔽))

/--
Evaluating `genBinomPoly 𝔽 k` at `x : 𝔽` yields `genBinom x k`.
-/
lemma eval_genBinomPoly {𝔽 : Type*} [Field 𝔽] (k : ℕ) (x : 𝔽) :
    (genBinomPoly 𝔽 k).eval x = genBinom x k := by
  simp [genBinomPoly, genBinom, eval_mul, eval_prod, eval_sub, div_eq_inv_mul]

/--
Truncated binomial square-root polynomial `q_{1/2}(z) = ∑_{k=0}^{r-1} binom(1/2, k) z^k`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 8B.5.
-/
noncomputable def binomSqrtPoly (𝔽 : Type*) [Field 𝔽] (r : ℕ) : Polynomial 𝔽 :=
  ∑ k ∈ Finset.range r, C (genBinom ((1 : 𝔽) / 2) k) * X ^ k

/--
Truncated binomial square-root operator `R = ∑_{k=0}^{r-1} binom(1/2, k) N^k` on `V`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 8B.5.
-/
noncomputable def binomSqrtOp {𝔽 : Type*} [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] (r : ℕ) (N : Module.End 𝔽 V) : Module.End 𝔽 V :=
  ∑ k ∈ Finset.range r, (genBinom ((1 : 𝔽) / 2) k) • N ^ k

/--
Bridge lemma identifying `binomSqrtOp r N` with polynomial evaluation of `binomSqrtPoly 𝔽 r`
at `N`.
-/
lemma binomSqrtOp_eq_aeval {𝔽 : Type*} [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] (r : ℕ) (N : Module.End 𝔽 V) :
    binomSqrtOp r N = Polynomial.aeval N (binomSqrtPoly 𝔽 r) := by
  unfold binomSqrtOp binomSqrtPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

-- Zone 4: Private Algebraic Helper Lemmas

/--
Chu-Vandermonde identity for generalized binomial coefficients over a characteristic-zero
field, proved via polynomial identity on `s + 1` consecutive natural numbers.
-/
private lemma genBinom_vandermonde {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] (x : 𝔽) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), genBinom x j * genBinom x (s - j) = genBinom (2 * x) s := by
  let P : Polynomial 𝔽 :=
    ∑ j ∈ Finset.range (s + 1), genBinomPoly 𝔽 j * genBinomPoly 𝔽 (s - j)
  let S : Polynomial 𝔽 := (genBinomPoly 𝔽 s).comp (C 2 * X)
  have h_eval_P : ∀ a : 𝔽, P.eval a =
      ∑ j ∈ Finset.range (s + 1), genBinom a j * genBinom a (s - j) := by
    intro a
    change (evalRingHom a) P = _
    simp only [P, map_sum, map_mul, coe_evalRingHom, eval_genBinomPoly]
  have h_eval_S : ∀ a : 𝔽, S.eval a = genBinom (2 * a) s := by
    intro a
    simp [S, eval_comp, eval_mul, eval_C, eval_X, eval_genBinomPoly]
  have h_nat_eq : ∀ t : ℕ, P.eval (t : 𝔽) = S.eval (t : 𝔽) := by
    intro t
    rw [h_eval_P, h_eval_S]
    have h_lhs : ∑ j ∈ Finset.range (s + 1), genBinom (t : 𝔽) j * genBinom (t : 𝔽) (s - j) =
        ∑ j ∈ Finset.range (s + 1), (Nat.choose t j : 𝔽) * (Nat.choose t (s - j) : 𝔽) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [genBinom_natCast, genBinom_natCast]
    have h_rhs : genBinom (2 * (t : 𝔽)) s = (Nat.choose (t + t) s : 𝔽) := by
      have h2t : (2 * (t : 𝔽)) = ((t + t : ℕ) : 𝔽) := by push_cast; ring
      rw [h2t, genBinom_natCast]
    rw [h_lhs, h_rhs]
    have h_vand : ∑ j ∈ Finset.range (s + 1), Nat.choose t j * Nat.choose t (s - j) =
        Nat.choose (t + t) s := by
      rw [Nat.add_choose_eq]
      exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => Nat.choose t i * Nat.choose t j) s).symm
    exact_mod_cast h_vand
  have h_poly_eq : P = S := by
    by_contra h_ne
    have h_sub_ne : P - S ≠ 0 := sub_ne_zero.mpr h_ne
    have h_inf : Set.Infinite {a : 𝔽 | (P - S).eval a = 0} := by
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨t, rfl⟩
      simp [eval_sub, h_nat_eq t]
    exact h_inf (Polynomial.finite_setOfPred_isRoot h_sub_ne)
  have h_at_x := congrArg (fun p : Polynomial 𝔽 => p.eval x) h_poly_eq
  rw [h_eval_P, h_eval_S] at h_at_x
  exact h_at_x

/--
Evaluating the Chu-Vandermonde sum at `x = 1/2` gives `1` for `s ∈ {0, 1}` and `0` for
`s ≥ 2`.
-/
private lemma half_binom_conv {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1),
        genBinom ((1 : 𝔽) / 2) j * genBinom ((1 : 𝔽) / 2) (s - j) =
      if s = 0 ∨ s = 1 then 1 else 0 := by
  rw [genBinom_vandermonde]
  have h2 : 2 * ((1 : 𝔽) / 2) = ((1 : ℕ) : 𝔽) := by
    norm_num
  rw [h2, genBinom_natCast]
  rcases s with _ | _ | s
  · simp
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < s + 2)]

/--
Coefficient of `X^s` in `(binomSqrtPoly 𝔽 r)^2` for `s < r` equals the full convolution sum.
-/
private lemma coeff_binomSqrtPoly_sq_lt {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    (r s : ℕ) (hs : s < r) :
    ((binomSqrtPoly 𝔽 r) ^ 2).coeff s = if s = 0 ∨ s = 1 then 1 else 0 := by
  rw [sq, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (binomSqrtPoly 𝔽 r).coeff i * (binomSqrtPoly 𝔽 r).coeff j) s]
  have h_coeff : ∀ k < r, (binomSqrtPoly 𝔽 r).coeff k = genBinom ((1 : 𝔽) / 2) k := by
    intro k hk
    simp [binomSqrtPoly, coeff_C_mul, coeff_X_pow, hk]
  have h_sum : ∑ j ∈ Finset.range (s + 1),
      (binomSqrtPoly 𝔽 r).coeff j * (binomSqrtPoly 𝔽 r).coeff (s - j) =
      ∑ j ∈ Finset.range (s + 1),
        genBinom ((1 : 𝔽) / 2) j * genBinom ((1 : 𝔽) / 2) (s - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < r := by
      rw [Finset.mem_range] at hj
      omega
    have hsub_lt : s - j < r := by omega
    rw [h_coeff j hj_lt, h_coeff (s - j) hsub_lt]
  rw [h_sum, half_binom_conv]

/--
Any operator `T` commuting with `N` commutes with all natural powers `N^k`.
-/
private lemma commute_pow_of_commute {𝔽 : Type*} [Field 𝔽] {V : Type*}
    [AddCommGroup V] [Module 𝔽 V] (T N : Module.End 𝔽 V)
    (h_comm : T * N = N * T) (k : ℕ) :
    T * N ^ k = N ^ k * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      T * N ^ (k + 1) = T * (N * N ^ k) := by rw [pow_succ']
      _ = (T * N) * N ^ k := by rw [mul_assoc]
      _ = (N * T) * N ^ k := by rw [h_comm]
      _ = N * (T * N ^ k) := by rw [mul_assoc]
      _ = N * (N ^ k * T) := by rw [ih]
      _ = (N * N ^ k) * T := by rw [mul_assoc]
      _ = N ^ (k + 1) * T := by rw [pow_succ']

-- Zone 5: Primary Target Theorem

/--
For any nilpotent linear operator `N` on an arbitrary vector space `V` over a
characteristic-zero field `𝔽` with `N^r = 0` (`r ≥ 1`), the truncated binomial operator
`R = binomSqrtOp r N` satisfies `R^2 = I + N`, is invertible in `Module.End 𝔽 V`, and
commutes with every operator in `Module.End 𝔽 V` that commutes with `N`.
-/
theorem exists_square_root_of_unipotent
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (N : Module.End 𝔽 V)
    (r : ℕ)
    (h_r : 1 ≤ r)
    (h_nil : N ^ r = 0) :
    let R := binomSqrtOp r N
    R ^ 2 = 1 + N ∧ IsUnit R ∧ ∀ T : Module.End 𝔽 V, T * N = N * T → T * R = R * T := by
  intro R
  -- Milestone 1: Establish `R^2 = 1 + N`, splitting `r = 1` and `r ≥ 2`.
  have h_sq : R ^ 2 = 1 + N := by
    by_cases h_one : r = 1
    · subst h_one
      have hN0 : N = 0 := by simpa using h_nil
      simp [R, binomSqrtOp, genBinom_zero, hN0]
    · have hr2 : 2 ≤ r := by omega
      have h_poly_eq : (binomSqrtPoly 𝔽 r) ^ 2 =
          1 + X + X ^ r * (∑ s ∈ Finset.range (r - 1),
            C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (s + r)) * X ^ s) := by
        ext s
        by_cases hs : s < r
        · rw [coeff_binomSqrtPoly_sq_lt r s hs]
          have h_xr : (X ^ r * (∑ i ∈ Finset.range (r - 1),
              C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (i + r)) * X ^ i)).coeff s = 0 := by
            rw [coeff_X_pow_mul']
            simp [Nat.not_le.mpr hs]
          rw [coeff_add, coeff_add, h_xr, add_zero, coeff_one, coeff_X]
          rcases s with _ | _ | s
          · simp
          · simp
          · simp
        · have hsr : r ≤ s := Nat.le_of_not_lt hs
          have h_lhs : (1 + X + X ^ r * (∑ i ∈ Finset.range (r - 1),
              C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (i + r)) * X ^ i)).coeff s =
              (∑ i ∈ Finset.range (r - 1),
                C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (i + r)) * X ^ i).coeff (s - r) := by
            rw [coeff_add, coeff_add, coeff_one, coeff_X, coeff_X_pow_mul']
            have hs0 : s ≠ 0 := by omega
            have hs1 : s ≠ 1 := by omega
            simp [hs0, Ne.symm hs1, hsr]
          rw [h_lhs]
          have h_sum_coeff : ∀ (t : Finset ℕ) (f : ℕ → Polynomial 𝔽),
              (∑ i ∈ t, f i).coeff (s - r) = ∑ i ∈ t, (f i).coeff (s - r) := by
            intro t f
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | @insert a t ha ih => simp [ha]
          rw [h_sum_coeff]
          by_cases h_bound : s - r < r - 1
          · rw [Finset.sum_eq_single (s - r)]
            · simp [coeff_C_mul, coeff_X_pow, Nat.sub_add_cancel hsr]
            · intro i _ hi
              simp [coeff_C_mul, coeff_X_pow, Ne.symm hi]
            · intro h_not
              exact absurd (Finset.mem_range.mpr h_bound) h_not
          · have h_deg_sum : ∑ i ∈ Finset.range (r - 1),
                (C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (i + r)) * X ^ i).coeff (s - r) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hi_lt : i < r - 1 := Finset.mem_range.mp hi
              have hi_ne : s - r ≠ i := by omega
              simp [coeff_C_mul, coeff_X_pow, hi_ne]
            rw [h_deg_sum]
            have h_coeff_zero : ((binomSqrtPoly 𝔽 r) ^ 2).coeff s = 0 := by
              rw [sq, coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              rw [Finset.mem_antidiagonal] at hp
              have h_or : r ≤ p.1 ∨ r ≤ p.2 := by omega
              rcases h_or with h1 | h2
              · have hc : (binomSqrtPoly 𝔽 r).coeff p.1 = 0 := by
                  simp [binomSqrtPoly, coeff_C_mul, coeff_X_pow]
                  intro h
                  omega
                simp [hc]
              · have hc : (binomSqrtPoly 𝔽 r).coeff p.2 = 0 := by
                  simp [binomSqrtPoly, coeff_C_mul, coeff_X_pow]
                  intro h
                  omega
                simp [hc]
            exact h_coeff_zero
      let g : Polynomial 𝔽 :=
        ∑ s ∈ Finset.range (r - 1),
          C (((binomSqrtPoly 𝔽 r) ^ 2).coeff (s + r)) * X ^ s
      calc
        R ^ 2 = (Polynomial.aeval N (binomSqrtPoly 𝔽 r)) ^ 2 := by
          rw [show R = binomSqrtOp r N from rfl, binomSqrtOp_eq_aeval]
        _ = Polynomial.aeval N ((binomSqrtPoly 𝔽 r) ^ 2) := by
          rw [map_pow]
        _ = Polynomial.aeval N (1 + X + X ^ r * g) := by
          congr 1
        _ = 1 + N + N ^ r * Polynomial.aeval N g := by
          simp [map_add, map_mul, map_pow, aeval_X, map_one]
        _ = 1 + N := by
          rw [h_nil, zero_mul, add_zero]
  -- Milestone 2: Establish invertibility via `U = ∑_{k=0}^{r-1} (-1)^k N^k`.
  have h_unit : IsUnit R := by
    let uPoly : Polynomial 𝔽 := ∑ k ∈ Finset.range r, C ((-1 : 𝔽) ^ k) * X ^ k
    let U : Module.End 𝔽 V := Polynomial.aeval N uPoly
    have h_inv_prod : (1 + N) * U = 1 := by
      have h_geom : (1 + X) * uPoly = 1 - (-X) ^ r := by
        simp only [uPoly]
        calc
          (1 + X) * ∑ k ∈ Finset.range r, C ((-1 : 𝔽) ^ k) * X ^ k
              = (1 - (-X)) * ∑ k ∈ Finset.range r, (-X) ^ k := by
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun k _ => ?_
                  rw [neg_eq_neg_one_mul, mul_pow]
                  simp [C_pow, C_neg, C_1]
                  ring
          _ = (1 : Polynomial 𝔽) - (-X) ^ r := by
                have h_g : ∀ m : ℕ,
                    ((1 : Polynomial 𝔽) - (-X)) * ∑ k ∈ Finset.range m, (-X : Polynomial 𝔽) ^ k =
                    (1 : Polynomial 𝔽) - (-X) ^ m := by
                  intro m
                  induction m with
                  | zero => simp
                  | succ m ih =>
                    rw [Finset.sum_range_succ, mul_add, ih]
                    ring
                exact h_g r
      have h_aeval := congrArg (Polynomial.aeval N) h_geom
      simp only [map_mul, map_add, map_one, aeval_X, map_sub, map_pow, map_neg] at h_aeval
      have h_neg_pow : (-N) ^ r = 0 := by
        rw [neg_pow, h_nil, mul_zero]
      rw [h_neg_pow, sub_zero] at h_aeval
      exact h_aeval
    have h_comm_RU : R * U = U * R := by
      rw [show R = binomSqrtOp r N from rfl, binomSqrtOp_eq_aeval]
      simp only [U, ← map_mul, mul_comm]
    refine ⟨⟨R, R * U, ?_, ?_⟩, rfl⟩
    · calc
        R * (R * U) = R ^ 2 * U := by rw [← mul_assoc, sq]
        _ = (1 + N) * U := by rw [h_sq]
        _ = 1 := h_inv_prod
    · calc
        (R * U) * R = R * (U * R) := by rw [mul_assoc]
        _ = R * (R * U) := by rw [← h_comm_RU]
        _ = R ^ 2 * U := by rw [← mul_assoc, sq]
        _ = (1 + N) * U := by rw [h_sq]
        _ = 1 := h_inv_prod
  -- Milestone 3: Establish commutation with every operator commuting with `N`.
  have h_comm_all : ∀ T : Module.End 𝔽 V, T * N = N * T → T * R = R * T := by
    intro T hTN
    calc
      T * R = T * ∑ k ∈ Finset.range r, (genBinom ((1 : 𝔽) / 2) k) • N ^ k := rfl
      _ = ∑ k ∈ Finset.range r, T * ((genBinom ((1 : 𝔽) / 2) k) • N ^ k) := by
        rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.range r, (genBinom ((1 : 𝔽) / 2) k) • (T * N ^ k) := by
        refine Finset.sum_congr rfl fun k _ => by simp [Algebra.mul_smul_comm]
      _ = ∑ k ∈ Finset.range r, (genBinom ((1 : 𝔽) / 2) k) • (N ^ k * T) := by
        refine Finset.sum_congr rfl fun k _ => by rw [commute_pow_of_commute T N hTN k]
      _ = ∑ k ∈ Finset.range r, ((genBinom ((1 : 𝔽) / 2) k) • N ^ k) * T := by
        refine Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_mul_assoc]
      _ = R * T := by rw [← Finset.sum_mul]; rfl
  exact ⟨h_sq, h_unit, h_comm_all⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `exists_square_root_of_unipotent` are jointly satisfiable
by a nonzero nilpotent operator on `ℝ²` of index `r = 2`.
-/
lemma exists_square_root_of_unipotent_witness :
    ∃ (N : Module.End ℝ (Fin 2 → ℝ)) (r : ℕ),
      1 ≤ r ∧
      N ≠ 0 ∧
      N ^ r = 0 := by
  let N : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 1, 0]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp }
  refine ⟨N, 2, by norm_num, ?_, ?_⟩
  · intro h_zero
    have h_val := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1] 0) h_zero
    norm_num [N] at h_val
  · ext x i
    rw [sq, mul_apply_eq_comp]
    fin_cases i <;> simp [N]

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.genBinom_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genBinom_zero

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.genBinom_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms genBinom_one

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.genBinom_natCast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genBinom_natCast

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.eval_genBinomPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eval_genBinomPoly

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.binomSqrtOp_eq_aeval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms binomSqrtOp_eq_aeval

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.exists_square_root_of_unipotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_square_root_of_unipotent

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.exists_square_root_of_unipotent_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_square_root_of_unipotent_witness

end QuantBible.LinearAnalysis1.Module8.Chapter3
