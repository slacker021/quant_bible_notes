import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ostrowsky's Rational Integral Criterion

Formalization of Chapter 6, Statement 10 (`OstrowskysRationalCriterion`):
* **Sufficiency (Propositions 1–2)**: Every finite sum of higher-order partial fraction terms
  `∑ i ∈ s, A_i / (x - α_i)^{ℓ_i}` with `ℓ_i ≥ 2` (i.e., zero simple-pole residues) admits the
  explicit rational primitive `∑ i ∈ s, A_i / ((1 - ℓ_i) (x - α_i)^{ℓ_i - 1})` away from the poles.
* **Necessity (Proposition 3)**: Differentiating any Laurent term `c (x - α)^n` produces
  `n c (x - α)^{n - 1}`; whenever the resulting exponent equals `-1`, we have `n = 0` and
  hence the residue coefficient `n c = 0`. In particular, for any negative power `n = -k`
  with `k ≥ 1`, the differentiated exponent `-k - 1` never equals `-1`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion

/-! ## Zone 1: Core Definitions -/

/-- A single partial fraction pole term `A / (x - α)^ℓ`. -/
noncomputable def PoleTerm (α : ℝ) (ℓ : ℕ) (A : ℝ) (x : ℝ) : ℝ :=
  A / (x - α) ^ ℓ

/-- The explicit rational primitive `A / ((1 - ℓ) * (x - α)^(ℓ - 1))` of `PoleTerm α ℓ A`
for `ℓ ≥ 2`. -/
noncomputable def PoleTermPrimitive (α : ℝ) (ℓ : ℕ) (A : ℝ) (x : ℝ) : ℝ :=
  A / ((1 - (ℓ : ℝ)) * (x - α) ^ (ℓ - 1))

/-- Algebraic representation of term-by-term differentiation of a Laurent term `c * (x - α)^n`:
maps `(c, n)` to `(n * c, n - 1)`. -/
def LaurentTermDeriv (c : ℝ) (n : ℤ) : ℝ × ℤ :=
  ((n : ℝ) * c, n - 1)

/-! ## Zone 2: Single-Term Derivative Lemma -/

/-- For any order `ℓ ≥ 2` and any `x ≠ α`, the rational function
`A / ((1 - ℓ) * (x - α)^(ℓ - 1))` has derivative `A / (x - α)^ℓ` at `x`. -/
theorem hasDerivAt_poleTermPrimitive {α A x : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hx : x ≠ α) :
    HasDerivAt (PoleTermPrimitive α ℓ A) (PoleTerm α ℓ A x) x := by
  have hxα : x - α ≠ 0 := sub_ne_zero.mpr hx
  have h1ℓ : (1 : ℝ) - (ℓ : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hm : ℓ - 1 ≥ 1 := by omega
  have hsub : HasDerivAt (fun y : ℝ => y - α) 1 x := (hasDerivAt_id x).sub_const α
  have hpow : HasDerivAt (fun y : ℝ => (y - α) ^ (ℓ - 1))
      (((ℓ - 1 : ℕ) : ℝ) * (x - α) ^ (ℓ - 1 - 1) * 1) x := by
    exact hsub.pow (ℓ - 1)
  have hpow_ne : (x - α) ^ (ℓ - 1) ≠ 0 := pow_ne_zero (ℓ - 1) hxα
  have hinv : HasDerivAt (fun y : ℝ => ((y - α) ^ (ℓ - 1))⁻¹)
      (-((((ℓ - 1 : ℕ) : ℝ) * (x - α) ^ (ℓ - 1 - 1) * 1) / ((x - α) ^ (ℓ - 1)) ^ 2)) x := by
    convert hpow.inv hpow_ne using 1
    ring
  have hmul : HasDerivAt
      (fun y : ℝ => (A / (1 - (ℓ : ℝ))) * ((y - α) ^ (ℓ - 1))⁻¹)
      ((A / (1 - (ℓ : ℝ))) *
        (-((((ℓ - 1 : ℕ) : ℝ) * (x - α) ^ (ℓ - 1 - 1) * 1) / ((x - α) ^ (ℓ - 1)) ^ 2))) x :=
    hinv.const_mul (A / (1 - (ℓ : ℝ)))
  have hfun : (fun y : ℝ => (A / (1 - (ℓ : ℝ))) * ((y - α) ^ (ℓ - 1))⁻¹) =
      PoleTermPrimitive α ℓ A := by
    funext y
    simp [PoleTermPrimitive, div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [hfun] at hmul
  convert hmul using 1
  simp only [PoleTerm, mul_one]
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    simp
  have hpow_eq : (x - α) ^ ℓ = (x - α) ^ (ℓ - 1 - 1) * (x - α) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_sq : ((x - α) ^ (ℓ - 1)) ^ 2 = (x - α) ^ (ℓ - 1 - 1) * (x - α) ^ (ℓ - 1 - 1) * (x - α) ^ 2 := by
    have : (x - α) ^ (ℓ - 1) = (x - α) ^ (ℓ - 1 - 1) * (x - α) := by
      conv_lhs => rw [show ℓ - 1 = (ℓ - 1 - 1) + 1 by omega, pow_succ]
    rw [this]
    ring
  rw [hcast, hpow_eq, hpow_sq]
  have hpow_ne2 : (x - α) ^ (ℓ - 1 - 1) ≠ 0 := pow_ne_zero (ℓ - 1 - 1) hxα
  have hxα2 : (x - α) ^ 2 ≠ 0 := pow_ne_zero 2 hxα
  field_simp [h1ℓ, hpow_ne2, hxα2]
  ring

/-! ## Zone 3: Sufficiency — Finite Sum of Higher-Order Pole Terms -/

/-- **Sufficiency (Propositions 1–2)**: Any finite sum of higher-order pole terms
`∑ i ∈ s, A_i / (x - α_i)^{ℓ_i}` with `ℓ_i ≥ 2` has the explicit rational primitive
`∑ i ∈ s, A_i / ((1 - ℓ_i) (x - α_i)^{ℓ_i - 1})` at every point `x` avoiding all poles. -/
theorem hasDerivAt_sum_poleTermPrimitive {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (ℓ : ι → ℕ) (A : ι → ℝ) {x : ℝ}
    (hℓ : ∀ i ∈ s, 2 ≤ ℓ i) (hx : ∀ i ∈ s, x ≠ α i) :
    HasDerivAt (fun y => ∑ i ∈ s, PoleTermPrimitive (α i) (ℓ i) (A i) y)
      (∑ i ∈ s, PoleTerm (α i) (ℓ i) (A i) x) x :=
  HasDerivAt.fun_sum fun i hi => hasDerivAt_poleTermPrimitive (hℓ i hi) (hx i hi)

/-! ## Zone 4: Necessity — Zero Residue of Differentiated Laurent Terms -/

/-- **Necessity (Proposition 3, algebraic core)**: Differentiating any Laurent term
`c * (x - α)^n` yields a term of exponent `-1` only when `n = 0`, in which case its
coefficient is `0`. -/
theorem laurentTermDeriv_coeff_neg_one_eq_zero (c : ℝ) (n : ℤ)
    (hexp : (LaurentTermDeriv c n).2 = -1) :
    (LaurentTermDeriv c n).1 = 0 := by
  simp only [LaurentTermDeriv] at hexp ⊢
  have hn : n = 0 := by omega
  rw [hn]
  simp

/-- Differentiating any negative-power term `c * (x - α)^(-k)` with `k ≥ 1` produces
exponent `-k - 1`, which never equals `-1`. -/
theorem laurentTermDeriv_neg_pow_ne_neg_one (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (LaurentTermDeriv c (-(k : ℤ))).2 ≠ -1 := by
  simp only [LaurentTermDeriv]
  omega

/-- Analytic version: for any integer `n`, the derivative of `c * (x - α)^n` at `x ≠ α`
is `n * c * (x - α)^(n - 1)`, and if `n - 1 = -1` then the coefficient `n * c` vanishes. -/
theorem hasDerivAt_zpow_coeff_neg_one_zero (c α x : ℝ) (n : ℤ) (hx : x ≠ α) :
    HasDerivAt (fun y : ℝ => c * (y - α) ^ n) ((n : ℝ) * c * (x - α) ^ (n - 1)) x ∧
    (n - 1 = -1 → (n : ℝ) * c = 0) := by
  refine ⟨?_, fun h => laurentTermDeriv_coeff_neg_one_eq_zero c n h⟩
  have hsub : HasDerivAt (fun y : ℝ => y - α) 1 x := (hasDerivAt_id x).sub_const α
  have hzpow : HasDerivAt (fun y : ℝ => (y - α) ^ n)
      ((n : ℝ) * (x - α) ^ (n - 1) * 1) x := by
    have h := (hasDerivAt_zpow n (x - α) (Or.inl (sub_ne_zero.mpr hx))).comp x hsub
    exact h
  have hmul := hzpow.const_mul c
  convert hmul using 1
  ring

/-! ## Zone 5: Combined Statement — Ostrowsky's Rational Integral Criterion -/

/-- **Ostrowsky's Rational Integral Criterion (core theorem)**:
1. Every finite sum of partial fraction terms with order `ℓ_i ≥ 2` (zero simple-pole residue)
   admits an explicit rational primitive away from the poles.
2. Differentiating any Laurent term produces zero coefficient at the simple-pole exponent `-1`. -/
theorem ostrowsky_rational_criterion {ι : Type*} (s : Finset ι)
    (α : ι → ℝ) (ℓ : ι → ℕ) (A : ι → ℝ) {x : ℝ}
    (hℓ : ∀ i ∈ s, 2 ≤ ℓ i) (hx : ∀ i ∈ s, x ≠ α i) :
    HasDerivAt (fun y => ∑ i ∈ s, PoleTermPrimitive (α i) (ℓ i) (A i) y)
      (∑ i ∈ s, PoleTerm (α i) (ℓ i) (A i) x) x ∧
    (∀ c : ℝ, ∀ n : ℤ, (LaurentTermDeriv c n).2 = -1 → (LaurentTermDeriv c n).1 = 0) :=
  ⟨hasDerivAt_sum_poleTermPrimitive s α ℓ A hℓ hx, laurentTermDeriv_coeff_neg_one_eq_zero⟩

/-! ## Zone 6: Non-Vacuity Witness -/

/-- Concrete witness: `1 / x^2` (order `ℓ = 2`, pole `α = 0`, coefficient `A = 1`) has
primitive `-1 / x` with derivative `1 / 4` at `x = 2`, and the differentiated constant term
`LaurentTermDeriv 5 0` has coefficient `0`. -/
theorem nonvacuity_witness :
    HasDerivAt (PoleTermPrimitive 0 2 1) (PoleTerm 0 2 1 2) 2 ∧
    (LaurentTermDeriv 5 0).1 = 0 :=
  ⟨hasDerivAt_poleTermPrimitive (by norm_num) (by norm_num),
   laurentTermDeriv_coeff_neg_one_eq_zero 5 0 rfl⟩

/-! ## Zone 7: Axiom Audit -/

#print axioms hasDerivAt_poleTermPrimitive
#print axioms hasDerivAt_sum_poleTermPrimitive
#print axioms laurentTermDeriv_coeff_neg_one_eq_zero
#print axioms ostrowsky_rational_criterion
#print axioms nonvacuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.OstrowskysRationalCriterion
