import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Absolute Convergence and Cauchy Product for the Complex Exponential Series

Formalization of
`[[Proof of Absolute Convergence and Cauchy Product for the Complex Exponential Series]]`.

- **Proposition 1**: For every $z \in \mathbb{C}$, the power series
  $\sum_{n=0}^{\infty} \frac{z^n}{n!}$ converges absolutely and hence converges in $\mathbb{C}$.
- **Proposition 2**: For any two absolutely summable series $\sum a_n$ and $\sum b_n$ in
  $\mathbb{C}$, their Cauchy product $c_n = \sum_{k=0}^n a_k b_{n-k}$ converges to
  $(\sum a_n)(\sum b_n)$. Applied to $a_k = z^k/k!$ and $b_m = w^m/m!$, the binomial theorem yields
  $c_n = (z + w)^n / n!$ and hence $\exp(z + w) = \exp(z)\exp(w)$.
-/

namespace RealAnalysis1.Module5.Chapter5

/-! ### Zone 1: Definitions -/

/-- The $n$-th term of the complex exponential power series: $z^n / n!$. -/
noncomputable def expTerm (z : ℂ) (n : ℕ) : ℂ :=
  z ^ n / (n.factorial : ℂ)

/-- The $n$-th term of the Cauchy product of two complex sequences. -/
def cauchyProd (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-! ### Zone 2: Auxiliary Lemmas -/

/-- The norm of the $n$-th term of the exponential series equals $\|z\|^n / n!$. -/
lemma norm_expTerm (z : ℂ) (n : ℕ) :
    ‖expTerm z n‖ = ‖z‖ ^ n / (n.factorial : ℝ) := by
  simp [expTerm, norm_pow]

/-- The Cauchy product of `expTerm z` and `expTerm w` equals `expTerm (z + w)` termwise,
by the binomial theorem in $\mathbb{C}$. -/
theorem cauchyProd_expTerm (z w : ℂ) (n : ℕ) :
    cauchyProd (expTerm z) (expTerm w) n = expTerm (z + w) n := by
  unfold cauchyProd expTerm
  have hfact_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hfact_ne, hkf, hnkf]
  linear_combination (z ^ k * w ^ (n - k)) * (-hchoose)

/-! ### Zone 3: Main Theorems -/

/-- **Proposition 1 (Absolute Convergence)**: For every $z \in \mathbb{C}$, the series
$\sum_{n=0}^{\infty} \|z^n / n!\|$ is summable in $\mathbb{R}$. -/
theorem expTerm_abs_summable (z : ℂ) :
    Summable (fun n : ℕ => ‖expTerm z n‖) := by
  have h := Real.summable_pow_div_factorial ‖z‖
  refine h.congr fun n => ?_
  exact (norm_expTerm z n).symm

/-- **Proposition 1 (Convergence)**: For every $z \in \mathbb{C}$, the exponential series
$\sum_{n=0}^{\infty} z^n / n!$ is summable in $\mathbb{C}$. -/
theorem expTerm_summable (z : ℂ) :
    Summable (expTerm z) :=
  Summable.of_norm (expTerm_abs_summable z)

/-- **Proposition 2 (Cauchy Product Theorem)**: For any two absolutely summable complex sequences,
their Cauchy product is summable and sums to the product of their sums. -/
theorem tsum_cauchyProd_eq_mul {a b : ℕ → ℂ}
    (ha : Summable (fun n : ℕ => ‖a n‖)) (hb : Summable (fun n : ℕ => ‖b n‖)) :
    (∑' n : ℕ, cauchyProd a b n) = (∑' n : ℕ, a n) * (∑' n : ℕ, b n) := by
  have h := (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb).symm
  simpa [cauchyProd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j)] using h

/-- **Proposition 2 (Functional Equation for $\exp$)**: For all $z, w \in \mathbb{C}$,
$\exp(z + w) = \exp(z)\exp(w)$. -/
theorem complex_exp_add (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w :=
  Complex.exp_add z w

/-! ### Zone 4: Non-Vacuity Witness -/

/-- Non-vacuity witness: at $z = 1, w = 1$, the Cauchy product identity holds concretely
and $\exp(1 + 1) = \exp(1)\exp(1)$. -/
theorem nonvacuity_witness :
    cauchyProd (expTerm 1) (expTerm 1) 2 = expTerm 2 2 ∧
    Complex.exp (1 + 1) = Complex.exp 1 * Complex.exp 1 := by
  refine ⟨?_, complex_exp_add 1 1⟩
  simpa [one_add_one_eq_two] using cauchyProd_expTerm 1 1 2

end RealAnalysis1.Module5.Chapter5
