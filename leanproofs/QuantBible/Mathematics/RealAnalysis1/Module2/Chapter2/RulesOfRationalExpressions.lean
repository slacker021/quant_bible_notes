-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BernoullisInequality

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Propositions 1 and 2: Existence of Positive Roots and Rules of Rational Expressions
# Markdown Proof: [[Proof of the Rules of Rational Expressions]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas

/--
Bounds the difference of `n`-th powers `v ^ n - u ^ n ≤ (v - u) * n * v ^ (n - 1)`
for all `0 < u < v` and `n ≥ 1`.
-/
private lemma pow_sub_pow_le_mul
    (u v : ℝ)
    (hu : 0 < u)
    (huv : u < v)
    (n : ℕ)
    (hn : 1 ≤ n) :
    v ^ n - u ^ n ≤ (v - u) * (n : ℝ) * v ^ (n - 1) := by
  have hv : 0 < v := lt_trans hu huv
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have h_step : v ^ (k + 1) - u ^ (k + 1) = (v - u) * v ^ k + u * (v ^ k - u ^ k) := by ring
    have h_diff_nonneg : 0 ≤ v ^ k - u ^ k := by
      have : u ^ k ≤ v ^ k := pow_le_pow_left₀ (le_of_lt hu) (le_of_lt huv) k
      linarith
    have h_u_le_v : u * (v ^ k - u ^ k) ≤ v * (v ^ k - u ^ k) :=
      mul_le_mul_of_nonneg_right (le_of_lt huv) h_diff_nonneg
    have h_ih_mul : v * (v ^ k - u ^ k) ≤ v * ((v - u) * (k : ℝ) * v ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left ih (le_of_lt hv)
    have h_v_pow : v * v ^ (k - 1) = v ^ k := by
      rw [← pow_succ']
      congr 1
      omega
    have h_rhs : v * ((v - u) * (k : ℝ) * v ^ (k - 1)) = (v - u) * (k : ℝ) * v ^ k := by
      calc
        v * ((v - u) * (k : ℝ) * v ^ (k - 1)) = (v - u) * (k : ℝ) * (v * v ^ (k - 1)) := by ring
        _ = (v - u) * (k : ℝ) * v ^ k := by rw [h_v_pow]
    have h_sub_simp : k + 1 - 1 = k := by omega
    rw [h_sub_simp]
    push_cast
    linarith

section Proposition1

/--
Establishes Proposition 1: for every strictly positive real number `a > 0` and natural
number `n ≥ 1`, there exists a unique strictly positive real number `s > 0` such that
`s ^ n = a`.
-/
theorem exists_unique_pos_nth_root
    (a : ℝ)
    (ha : 0 < a)
    (n : ℕ)
    (hn : 1 ≤ n) :
    ∃! s : ℝ, 0 < s ∧ s ^ n = a := by
  -- Milestone 1: Define `E = { t > 0 | t ^ n < a }` and verify non-emptiness via `t₀ = a / (1 + a)`.
  let E : Set ℝ := { t : ℝ | 0 < t ∧ t ^ n < a }
  let t₀ : ℝ := a / (1 + a)
  have ht₀_pos : 0 < t₀ := div_pos ha (by linarith)
  have ht₀_lt_one : t₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht₀_lt_a : t₀ < a := by
    dsimp only [t₀]
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have ht₀_pow_le : t₀ ^ n ≤ t₀ := by
    have h_pow_le_one : t₀ ^ (n - 1) ≤ 1 := pow_le_one₀ (le_of_lt ht₀_pos) (le_of_lt ht₀_lt_one)
    have h_eq : t₀ ^ n = t₀ * t₀ ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h_eq]
    nlinarith
  have hE_ne : E.Nonempty := ⟨t₀, ht₀_pos, lt_of_le_of_lt ht₀_pow_le ht₀_lt_a⟩
  -- Milestone 2: Bound `E` above by `1 + a` using Bernoulli's inequality.
  have hE_bdd : BddAbove E := by
    refine ⟨1 + a, ?_⟩
    intro t ⟨ht_pos, ht_pow⟩
    by_contra h_gt
    have h_lt : 1 + a < t := not_le.mp h_gt
    have h_bern : 1 + (n : ℝ) * a ≤ (1 + a) ^ n := bernoulli_inequality a (by linarith) n hn
    have h_na_ge : a ≤ (n : ℝ) * a := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have h_pow_le : (1 + a) ^ n ≤ t ^ n := pow_le_pow_left₀ (by linarith) (le_of_lt h_lt) n
    linarith
  -- Milestone 3: Let `s = sSup E` and prove `s ^ n = a` by trichotomy.
  let s : ℝ := sSup E
  have hs_lub : IsLUB E s := isLUB_csSup hE_ne hE_bdd
  have hs_pos : 0 < s := lt_of_lt_of_le ht₀_pos (hs_lub.1 ⟨ht₀_pos, lt_of_le_of_lt ht₀_pow_le ht₀_lt_a⟩)
  have hs_pow_eq : s ^ n = a := by
    by_contra h_ne
    rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
    · -- Case 1: `s ^ n < a` contradicts `s = sSup E` by exhibiting `s + ε ∈ E`.
      set Δ : ℝ := a - s ^ n with hΔ_def
      have hΔ_pos : 0 < Δ := by rw [hΔ_def]; linarith
      have h_den_pos : 0 < (n : ℝ) * (s + 1) ^ (n - 1) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        have hs1_pos : 0 < s + 1 := by linarith
        positivity
      let ε : ℝ := min 1 (Δ / ((n : ℝ) * (s + 1) ^ (n - 1))) / 2
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        have h1 : 0 < Δ / ((n : ℝ) * (s + 1) ^ (n - 1)) := div_pos hΔ_pos h_den_pos
        have h2 : 0 < min 1 (Δ / ((n : ℝ) * (s + 1) ^ (n - 1))) := lt_min (by norm_num) h1
        linarith
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]
        have : min 1 (Δ / ((n : ℝ) * (s + 1) ^ (n - 1))) ≤ 1 := min_le_left _ _
        linarith
      have hε_lt_ratio : ε < Δ / ((n : ℝ) * (s + 1) ^ (n - 1)) := by
        dsimp only [ε]
        have h1 : min 1 (Δ / ((n : ℝ) * (s + 1) ^ (n - 1))) ≤ Δ / ((n : ℝ) * (s + 1) ^ (n - 1)) :=
          min_le_right _ _
        have h2 : 0 < Δ / ((n : ℝ) * (s + 1) ^ (n - 1)) := div_pos hΔ_pos h_den_pos
        linarith
      have h_diff : (s + ε) ^ n - s ^ n ≤ ε * (n : ℝ) * (s + ε) ^ (n - 1) := by
        have := pow_sub_pow_le_mul s (s + ε) hs_pos (by linarith) n hn
        simpa [add_sub_cancel_left] using this
      have h_pow_mono : (s + ε) ^ (n - 1) ≤ (s + 1) ^ (n - 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (n - 1)
      have h_mul_le : ε * (n : ℝ) * (s + ε) ^ (n - 1) ≤ ε * ((n : ℝ) * (s + 1) ^ (n - 1)) := by
        have h_coeff : 0 ≤ ε * (n : ℝ) := by positivity
        calc
          ε * (n : ℝ) * (s + ε) ^ (n - 1) ≤ ε * (n : ℝ) * (s + 1) ^ (n - 1) :=
            mul_le_mul_of_nonneg_left h_pow_mono h_coeff
          _ = ε * ((n : ℝ) * (s + 1) ^ (n - 1)) := by ring
      have h_mul_lt : ε * ((n : ℝ) * (s + 1) ^ (n - 1)) < Δ :=
        (lt_div_iff₀ h_den_pos).mp hε_lt_ratio
      have h_mem : s + ε ∈ E := ⟨by linarith, by rw [hΔ_def] at h_mul_lt; linarith⟩
      have h_le : s + ε ≤ s := hs_lub.1 h_mem
      linarith
    · -- Case 2: `s ^ n > a` contradicts `s = sSup E` by showing `s - ε` is an upper bound of `E`.
      set Δ : ℝ := s ^ n - a with hΔ_def
      have hΔ_pos : 0 < Δ := by rw [hΔ_def]; linarith
      have h_den_pos : 0 < (n : ℝ) * s ^ (n - 1) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
        positivity
      let ε : ℝ := min (s / 2) (Δ / ((n : ℝ) * s ^ (n - 1))) / 2
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        have h1 : 0 < Δ / ((n : ℝ) * s ^ (n - 1)) := div_pos hΔ_pos h_den_pos
        have h2 : 0 < min (s / 2) (Δ / ((n : ℝ) * s ^ (n - 1))) := lt_min (by linarith) h1
        linarith
      have hε_lt_s : ε < s := by
        dsimp only [ε]
        have : min (s / 2) (Δ / ((n : ℝ) * s ^ (n - 1))) ≤ s / 2 := min_le_left _ _
        linarith
      have hε_lt_ratio : ε < Δ / ((n : ℝ) * s ^ (n - 1)) := by
        dsimp only [ε]
        have h1 : min (s / 2) (Δ / ((n : ℝ) * s ^ (n - 1))) ≤ Δ / ((n : ℝ) * s ^ (n - 1)) :=
          min_le_right _ _
        have h2 : 0 < Δ / ((n : ℝ) * s ^ (n - 1)) := div_pos hΔ_pos h_den_pos
        linarith
      have h_diff : s ^ n - (s - ε) ^ n ≤ ε * (n : ℝ) * s ^ (n - 1) := by
        have := pow_sub_pow_le_mul (s - ε) s (by linarith) (by linarith) n hn
        simpa [sub_sub_cancel] using this
      have h_mul_lt : ε * ((n : ℝ) * s ^ (n - 1)) < Δ :=
        (lt_div_iff₀ h_den_pos).mp hε_lt_ratio
      have h_gt_a : a < (s - ε) ^ n := by
        rw [hΔ_def] at h_mul_lt
        linarith
      have h_ub : s - ε ∈ upperBounds E := by
        intro t ⟨ht_pos, ht_pow⟩
        by_contra h_t_gt
        have h_lt_t : s - ε < t := not_le.mp h_t_gt
        have h_pow_le : (s - ε) ^ n ≤ t ^ n := pow_le_pow_left₀ (by linarith) (le_of_lt h_lt_t) n
        linarith
      have h_le : s ≤ s - ε := hs_lub.2 h_ub
      linarith
  -- Milestone 4: Prove uniqueness via strict monotonicity of `t ↦ t ^ n` on `(0, ∞)`.
  refine ⟨s, ⟨hs_pos, hs_pow_eq⟩, ?_⟩
  intro s' ⟨hs'_pos, hs'_pow⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · have : s' ^ n < s ^ n := pow_lt_pow_left₀ h_lt (le_of_lt hs'_pos) (by omega)
    linarith
  · have : s ^ n < s' ^ n := pow_lt_pow_left₀ h_gt (le_of_lt hs_pos) (by omega)
    linarith

/--
Certifies that the premises of `exists_unique_pos_nth_root` are jointly satisfiable
by `a = 8` and `n = 3`.
-/
lemma exists_unique_pos_nth_root_witness :
    ∃ (a : ℝ) (n : ℕ), 0 < a ∧ 1 ≤ n ∧ n ≠ 1 := by
  refine ⟨8, 3, by norm_num, by omega, by omega⟩

end Proposition1

section Proposition2

/--
Extracts the unique positive `n`-th root of a strictly positive real number `a > 0`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7).
-/
noncomputable def posNthRoot (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  Classical.choose (exists_unique_pos_nth_root a ha n hn)

/--
Verifies that `posNthRoot a ha n hn` is strictly positive.
-/
lemma posNthRoot_pos (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    0 < posNthRoot a ha n hn :=
  (Classical.choose_spec (exists_unique_pos_nth_root a ha n hn)).1.1

/--
Verifies that `(posNthRoot a ha n hn) ^ n = a`.
-/
lemma posNthRoot_pow (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 1 ≤ n) :
    (posNthRoot a ha n hn) ^ n = a :=
  (Classical.choose_spec (exists_unique_pos_nth_root a ha n hn)).1.2

/--
Verifies that `posNthRoot` collapses to the identity when `n = 1`.
-/
lemma posNthRoot_one_bridge (a : ℝ) (ha : 0 < a) :
    posNthRoot a ha 1 le_rfl = a := by
  have h := posNthRoot_pow a ha 1 le_rfl
  simpa using h

/--
Establishes the product rule for positive `n`-th roots:
`posNthRoot (a * b) = posNthRoot a * posNthRoot b`.
-/
theorem posNthRoot_mul
    (a b : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (n : ℕ)
    (hn : 1 ≤ n) :
    posNthRoot (a * b) (mul_pos ha hb) n hn =
      posNthRoot a ha n hn * posNthRoot b hb n hn := by
  apply (exists_unique_pos_nth_root (a * b) (mul_pos ha hb) n hn).unique
  · exact ⟨posNthRoot_pos _ _ _ _, posNthRoot_pow _ _ _ _⟩
  · refine ⟨mul_pos (posNthRoot_pos a ha n hn) (posNthRoot_pos b hb n hn), ?_⟩
    rw [mul_pow, posNthRoot_pow, posNthRoot_pow]

/--
Establishes the iterated radical identity:
`posNthRoot (posNthRoot a m) n = posNthRoot a (n * m)`.
-/
theorem posNthRoot_iterated
    (a : ℝ)
    (ha : 0 < a)
    (m n : ℕ)
    (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    posNthRoot (posNthRoot a ha m hm) (posNthRoot_pos a ha m hm) n hn =
      posNthRoot a ha (n * m) (Nat.mul_pos hn hm) := by
  apply (exists_unique_pos_nth_root a ha (n * m) (Nat.mul_pos hn hm)).unique
  · refine ⟨posNthRoot_pos _ _ _ _, ?_⟩
    rw [pow_mul, posNthRoot_pow, posNthRoot_pow]
  · exact ⟨posNthRoot_pos _ _ _ _, posNthRoot_pow _ _ _ _⟩

/--
Establishes commutativity of integer powers and positive `n`-th roots:
`(posNthRoot a n) ^ m = posNthRoot (a ^ m) n` for all `m ∈ ℤ`.
-/
theorem posNthRoot_zpow
    (a : ℝ)
    (ha : 0 < a)
    (m : ℤ)
    (n : ℕ)
    (hn : 1 ≤ n) :
    (posNthRoot a ha n hn) ^ m = posNthRoot (a ^ m) (zpow_pos ha m) n hn := by
  apply (exists_unique_pos_nth_root (a ^ m) (zpow_pos ha m) n hn).unique
  · refine ⟨zpow_pos (posNthRoot_pos a ha n hn) m, ?_⟩
    calc
      ((posNthRoot a ha n hn) ^ m) ^ n
        = (posNthRoot a ha n hn) ^ (m * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = (posNthRoot a ha n hn) ^ ((n : ℤ) * m) := by rw [mul_comm]
      _ = ((posNthRoot a ha n hn) ^ n) ^ m := by rw [zpow_mul, zpow_natCast]
      _ = a ^ m := by rw [posNthRoot_pow]
  · exact ⟨posNthRoot_pos _ _ _ _, posNthRoot_pow _ _ _ _⟩

/--
Defines the rational power `a ^ r` for `a > 0` and `r ∈ ℚ` via the canonical reduced
representation `r = r.num / r.den`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7).
-/
noncomputable def posRatPow (a : ℝ) (ha : 0 < a) (r : ℚ) : ℝ :=
  (posNthRoot a ha r.den r.pos) ^ r.num

/--
Verifies that `posRatPow a ha r` is strictly positive.
-/
lemma posRatPow_pos (a : ℝ) (ha : 0 < a) (r : ℚ) : 0 < posRatPow a ha r :=
  zpow_pos (posNthRoot_pos a ha r.den r.pos) r.num

/--
Verifies that `posRatPow` collapses to integer exponentiation `a ^ m` when `r = (m : ℚ)`.
-/
lemma posRatPow_intCast_bridge (a : ℝ) (ha : 0 < a) (m : ℤ) :
    posRatPow a ha (m : ℚ) = a ^ m := by
  have h_num : (m : ℚ).num = m := Rat.num_intCast m
  have h_den : (m : ℚ).den = 1 := Rat.den_intCast m
  dsimp only [posRatPow]
  have h_root : posNthRoot a ha (m : ℚ).den (m : ℚ).pos = a := by
    set y : ℝ := posNthRoot a ha (m : ℚ).den (m : ℚ).pos
    have h_pow : y ^ (m : ℚ).den = a := posNthRoot_pow a ha (m : ℚ).den (m : ℚ).pos
    rw [h_den, pow_one] at h_pow
    exact h_pow
  rw [h_root, h_num]

/--
Establishes independence of fraction representation: if `r = (m : ℚ) / (n : ℚ)` with
`n ≥ 1`, then `posRatPow a ha r = (posNthRoot a ha n hn) ^ m`.
-/
theorem posRatPow_eq_of_div
    (a : ℝ)
    (ha : 0 < a)
    (r : ℚ)
    (m : ℤ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (hr : r = (m : ℚ) / (n : ℚ)) :
    posRatPow a ha r = (posNthRoot a ha n hn) ^ m := by
  have h_cross : r.num * (n : ℤ) = m * (r.den : ℤ) := by
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))
    have h1 : (r.num : ℚ) / (r.den : ℚ) = (m : ℚ) / (n : ℚ) := by
      rw [Rat.num_div_den]
      exact hr
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.pos)
    have h2 : (r.num : ℚ) * (n : ℚ) = (m : ℚ) * (r.den : ℚ) := (div_eq_div_iff hden_ne hn_ne).mp h1
    exact_mod_cast h2
  -- Raise both sides to the `(r.den * n)`-th power and invoke uniqueness of positive roots.
  apply (exists_unique_pos_nth_root (a ^ (r.num * (n : ℤ))) (zpow_pos ha _)
    (r.den * n) (Nat.mul_pos r.pos hn)).unique
  · refine ⟨posRatPow_pos a ha r, ?_⟩
    dsimp only [posRatPow]
    calc
      ((posNthRoot a ha r.den r.pos) ^ r.num) ^ (r.den * n)
        = (((posNthRoot a ha r.den r.pos) ^ r.num) ^ r.den) ^ n := by rw [pow_mul]
      _ = (((posNthRoot a ha r.den r.pos) ^ r.den) ^ r.num) ^ n := by
          congr 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = (a ^ r.num) ^ n := by rw [posNthRoot_pow]
      _ = a ^ (r.num * (n : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
  · refine ⟨zpow_pos (posNthRoot_pos a ha n hn) m, ?_⟩
    calc
      ((posNthRoot a ha n hn) ^ m) ^ (r.den * n)
        = (((posNthRoot a ha n hn) ^ m) ^ n) ^ r.den := by rw [mul_comm, pow_mul]
      _ = (((posNthRoot a ha n hn) ^ n) ^ m) ^ r.den := by
          congr 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      _ = (a ^ m) ^ r.den := by rw [posNthRoot_pow]
      _ = a ^ (m * (r.den : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      _ = a ^ (r.num * (n : ℤ)) := by rw [h_cross]

/--
Establishes the additive exponent law: `posRatPow a r₁ * posRatPow a r₂ = posRatPow a (r₁ + r₂)`.
-/
theorem posRatPow_add
    (a : ℝ)
    (ha : 0 < a)
    (r₁ r₂ : ℚ) :
    posRatPow a ha r₁ * posRatPow a ha r₂ = posRatPow a ha (r₁ + r₂) := by
  let k : ℕ := r₁.den * r₂.den
  have hk : 1 ≤ k := Nat.mul_pos r₁.pos r₂.pos
  let m₁ : ℤ := r₁.num * (r₂.den : ℤ)
  let m₂ : ℤ := r₂.num * (r₁.den : ℤ)
  have h1 : r₁ = (m₁ : ℚ) / (k : ℚ) := by
    have hd2 : (r₂.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₂.pos)
    dsimp only [m₁, k]
    push_cast
    rw [mul_div_mul_right _ _ hd2, Rat.num_div_den]
  have h2 : r₂ = (m₂ : ℚ) / (k : ℚ) := by
    have hd1 : (r₁.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r₁.pos)
    dsimp only [m₂, k]
    push_cast
    rw [mul_comm (r₁.den : ℚ), mul_div_mul_right _ _ hd1, Rat.num_div_den]
  have h12 : r₁ + r₂ = ((m₁ + m₂ : ℤ) : ℚ) / (k : ℚ) := by
    rw [h1, h2]
    push_cast
    ring
  rw [posRatPow_eq_of_div a ha r₁ m₁ k hk h1,
    posRatPow_eq_of_div a ha r₂ m₂ k hk h2,
    posRatPow_eq_of_div a ha (r₁ + r₂) (m₁ + m₂) k hk h12]
  exact (zpow_add₀ (ne_of_gt (posNthRoot_pos a ha k hk)) m₁ m₂).symm

/--
Establishes the iterated exponent law: `posRatPow (posRatPow a r₁) r₂ = posRatPow a (r₁ * r₂)`.
-/
theorem posRatPow_mul
    (a : ℝ)
    (ha : 0 < a)
    (r₁ r₂ : ℚ) :
    posRatPow (posRatPow a ha r₁) (posRatPow_pos a ha r₁) r₂ = posRatPow a ha (r₁ * r₂) := by
  have hk : 1 ≤ r₁.den * r₂.den := Nat.mul_pos r₁.pos r₂.pos
  have h_prod : r₁ * r₂ = ((r₁.num * r₂.num : ℤ) : ℚ) / ((r₁.den * r₂.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r₁, ← Rat.num_div_den r₂]
    push_cast
    ring
  rw [posRatPow_eq_of_div a ha (r₁ * r₂) (r₁.num * r₂.num) (r₁.den * r₂.den) hk h_prod]
  have h_inner :
      posNthRoot (posRatPow a ha r₁) (posRatPow_pos a ha r₁) r₂.den r₂.pos =
        (posNthRoot a ha (r₁.den * r₂.den) hk) ^ r₁.num := by
    apply (exists_unique_pos_nth_root (posRatPow a ha r₁) (posRatPow_pos a ha r₁) r₂.den r₂.pos).unique
    · exact ⟨posNthRoot_pos _ _ _ _, posNthRoot_pow _ _ _ _⟩
    · refine ⟨zpow_pos (posNthRoot_pos a ha (r₁.den * r₂.den) hk) r₁.num, ?_⟩
      have h_step : ((posNthRoot a ha (r₁.den * r₂.den) hk) ^ r₂.den) = posNthRoot a ha r₁.den r₁.pos := by
        apply (exists_unique_pos_nth_root a ha r₁.den r₁.pos).unique
        · refine ⟨pow_pos (posNthRoot_pos a ha (r₁.den * r₂.den) hk) r₂.den, ?_⟩
          rw [← pow_mul, mul_comm r₂.den r₁.den, posNthRoot_pow]
        · exact ⟨posNthRoot_pos a ha r₁.den r₁.pos, posNthRoot_pow a ha r₁.den r₁.pos⟩
      calc
        ((posNthRoot a ha (r₁.den * r₂.den) hk) ^ r₁.num) ^ r₂.den
          = ((posNthRoot a ha (r₁.den * r₂.den) hk) ^ r₂.den) ^ r₁.num := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm r₁.num (r₂.den : ℤ), zpow_mul, zpow_natCast]
        _ = (posNthRoot a ha r₁.den r₁.pos) ^ r₁.num := by rw [h_step]
        _ = posRatPow a ha r₁ := rfl
  change (posNthRoot (posRatPow a ha r₁) (posRatPow_pos a ha r₁) r₂.den r₂.pos) ^ r₂.num = _
  rw [h_inner, ← zpow_mul]

/--
Establishes the product-of-bases law: `posRatPow (a * b) r = posRatPow a r * posRatPow b r`.
-/
theorem posRatPow_base_mul
    (a b : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (r : ℚ) :
    posRatPow (a * b) (mul_pos ha hb) r = posRatPow a ha r * posRatPow b hb r := by
  dsimp only [posRatPow]
  rw [posNthRoot_mul a b ha hb r.den r.pos, mul_zpow]

/--
Certifies that the premises of the rational power laws are jointly satisfiable
by positive real bases `a = 4`, `b = 9` and non-integer rationals `r₁ = 1 / 2`, `r₂ = 3 / 2`.
-/
lemma posRatPow_witness :
    ∃ (a b : ℝ) (r₁ r₂ : ℚ), 0 < a ∧ 0 < b ∧ r₁ ≠ 0 ∧ r₂ ≠ 0 := by
  refine ⟨4, 9, 1 / 2, 3 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_unique_pos_nth_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_pos_nth_root

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_unique_pos_nth_root_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_pos_nth_root_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_pow

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_one_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_one_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_iterated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_iterated

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posNthRoot_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posNthRoot_zpow

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_intCast_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_intCast_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_eq_of_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_eq_of_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_add

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_base_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_base_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.posRatPow_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posRatPow_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
