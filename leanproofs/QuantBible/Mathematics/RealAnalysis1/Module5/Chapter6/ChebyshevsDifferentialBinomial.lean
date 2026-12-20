import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chebyshev's Differential Binomial Integration Criterion (Sufficiency)

Source:
- `src/Mathematics/Real Analysis 1/Module 5 - Differentiation/Chapter 6 - Primitives.md` (L336–348)
- `Proofs and Derivations/Chapter 6/Proof of Chebyshev's Differential Binomial Theorem.md`

Formalizes the **sufficiency** direction (Propositions 1–3, matching the chapter's scoped proof):
the algebraic rationalization change-of-variables identities on `x > 0` (`z > 0`, `t > 0`) for each
of Chebyshev's three cases:
1. Case 1 (`r ∈ ℤ`): substituting `x = t ^ N` (where `N : ℕ` clears the denominators of `p, q`)
   turns `x^p * (a + b * x^q)^r * (N * t^(N - 1))` into a function with exclusively integer exponents.
2. Case 2 (`(p + 1) / q ∈ ℤ`): substituting `a + b * z = t ^ s` (where `r = u / s`, `s > 0`)
   turns `z^((p + 1)/q - 1) * (a + b * z)^r` into `z^(k - 1) * t^u` with integer exponents `k - 1, u`.
3. Case 3 (`(p + 1) / q + r ∈ ℤ`): factoring out `z^r` and substituting `a * z⁻¹ + b = t ^ s`
   turns `z^((p + 1)/q - 1) * (a + b * z)^r` into `z^(k - 1) * t^u` with integer exponents `k - 1, u`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial

/-! ## Zone 1: Parameters and Differential Binomial Integrand -/

/-- The differential binomial integrand `f(x) = x^p * (a + b * x^q)^r` for real parameters. -/
noncomputable def diffBinomial (a b p q r x : ℝ) : ℝ :=
  x ^ p * (a + b * x ^ q) ^ r

/-- The reduced integrand in `z = x^q` (up to the constant factor `1 / q`). -/
noncomputable def reducedIntegrand (a b p q r z : ℝ) : ℝ :=
  z ^ ((p + 1) / q - 1) * (a + b * z) ^ r

/-- Predicate asserting a rational number is an integer (represented via `∃ k : ℤ`). -/
def isInt (x : ℚ) : Prop := ∃ k : ℤ, (k : ℚ) = x

/-! ## Zone 2: Elementary `rpow` Rationalization Helpers -/

lemma rpow_nat_mul_eq_zpow {t : ℝ} (ht : 0 < t) {N : ℕ} {α : ℝ} {m : ℤ}
    (hm : α * (N : ℝ) = (m : ℝ)) :
    (t ^ N) ^ α = t ^ m := by
  rw [← Real.rpow_natCast t N, ← Real.rpow_mul ht.le, mul_comm, hm, Real.rpow_intCast]

lemma rpow_nat_div_eq_zpow {t : ℝ} (ht : 0 < t) {s : ℕ} (hs : 0 < s) (u : ℤ) :
    (t ^ s) ^ ((u : ℝ) / (s : ℝ)) = t ^ u := by
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [← Real.rpow_natCast t s, ← Real.rpow_mul ht.le]
  have h_exp : (s : ℝ) * ((u : ℝ) / (s : ℝ)) = (u : ℝ) := by field_simp [hs_ne]
  rw [h_exp, Real.rpow_intCast]

/-! ## Zone 3: Factoring Lemma for Nonnegative Base -/

lemma factor_z_rpow {z a b r : ℝ} (hz : 0 < z) (hpos : 0 ≤ a * z⁻¹ + b) :
    (a + b * z) ^ r = z ^ r * (a * z⁻¹ + b) ^ r := by
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have h_eq : a + b * z = z * (a * z⁻¹ + b) := by
    field_simp [hz_ne]
  rw [h_eq, Real.mul_rpow hz.le hpos]

/-! ## Zone 4: Case 1 — `r ∈ ℤ` (Rationalization via `x = t^N`) -/

/-- Proposition 1 (Case 1): If `r : ℤ` and `N : ℕ` clears the denominators of `p` and `q`
(`p * N = m₁`, `q * N = m₂`), then substituting `x = t ^ N` (`t > 0`) transforms the
differential binomial integrand times `N * t ^ (N - 1)` into an expression whose exponents
are all integers. -/
theorem case1_rationalization {a b p q t : ℝ} {r m₁ m₂ : ℤ} {N : ℕ}
    (ht : 0 < t)
    (hp : p * (N : ℝ) = (m₁ : ℝ))
    (hq : q * (N : ℝ) = (m₂ : ℝ)) :
    diffBinomial a b p q (r : ℝ) (t ^ N) * ((N : ℝ) * t ^ (N - 1)) =
      (N : ℝ) * t ^ m₁ * t ^ (N - 1) * (a + b * t ^ m₂) ^ r := by
  simp only [diffBinomial]
  rw [rpow_nat_mul_eq_zpow ht hp, rpow_nat_mul_eq_zpow ht hq, Real.rpow_intCast]
  ring

/-! ## Zone 5: Case 2 — `(p + 1) / q ∈ ℤ` (Rationalization via `a + b * z = t^s`) -/

/-- Proposition 2 (Case 2): If `(p + 1) / q = k : ℤ` and `r = u / s` (`s > 0`), then under
`a + b * z = t ^ s` (`z > 0`, `t > 0`), the reduced integrand becomes `z^(k - 1) * t^u`
with integer exponents `k - 1` and `u`. -/
theorem case2_rationalization {a b p q z t : ℝ} {k u : ℤ} {s : ℕ}
    (hz : 0 < z) (ht : 0 < t) (hs : 0 < s)
    (hk : (p + 1) / q = (k : ℝ))
    (ht_eq : a + b * z = t ^ s) :
    reducedIntegrand a b p q ((u : ℝ) / (s : ℝ)) z =
      z ^ (k - 1) * t ^ u := by
  simp only [reducedIntegrand, hk, ht_eq]
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [hk_sub, Real.rpow_intCast, rpow_nat_div_eq_zpow ht hs u]

/-! ## Zone 6: Case 3 — `(p + 1) / q + r ∈ ℤ` (Rationalization via `a * z⁻¹ + b = t^s`) -/

/-- Proposition 3 (Case 3): If `(p + 1) / q + r = k : ℤ` and `r = u / s` (`s > 0`), then under
`a * z⁻¹ + b = t ^ s` (`z > 0`, `t > 0`), the reduced integrand becomes `z^(k - 1) * t^u`
with integer exponents `k - 1` and `u`. -/
theorem case3_rationalization {a b p q z t : ℝ} {k u : ℤ} {s : ℕ}
    (hz : 0 < z) (ht : 0 < t) (hs : 0 < s)
    (hk : (p + 1) / q + (u : ℝ) / (s : ℝ) = (k : ℝ))
    (ht_eq : a * z⁻¹ + b = t ^ s) :
    reducedIntegrand a b p q ((u : ℝ) / (s : ℝ)) z =
      z ^ (k - 1) * t ^ u := by
  simp only [reducedIntegrand]
  have hpos : 0 ≤ a * z⁻¹ + b := by rw [ht_eq]; positivity
  rw [factor_z_rpow hz hpos, ← mul_assoc, ← Real.rpow_add hz]
  have h_exp : (p + 1) / q - 1 + (u : ℝ) / (s : ℝ) = ((k - 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [h_exp, Real.rpow_intCast, ht_eq, rpow_nat_div_eq_zpow ht hs u]

/-! ## Zone 7: Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for Case 2:
`p = 1`, `q = 2`, `r = 1/2` (`u = 1, s = 2`), `a = 1`, `b = 1`, `z = 3`, `t = 2`
satisfies `(p + 1) / q = 1 ∈ ℤ` and `a + b * z = 4 = t^2`. -/
example :
    reducedIntegrand 1 1 1 2 ((1 : ℤ) / (2 : ℕ)) 3 = (3 : ℝ) ^ ((1 : ℤ) - 1) * (2 : ℝ) ^ (1 : ℤ) :=
  case2_rationalization (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChebyshevsDifferentialBinomial
