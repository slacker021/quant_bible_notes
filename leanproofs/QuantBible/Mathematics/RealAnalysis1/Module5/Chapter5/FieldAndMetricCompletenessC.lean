/-
# Field and Metric Completeness of ℂ

Backlink: [[Proof of Algebraic and Metric Completeness of C]]

Formalizes:
- **Proposition 1**: The algebraic structure `ℂ` (modeled explicitly as pairs `(x, y) : ℝ × ℝ`
  with componentwise addition and complex multiplication
  `(x₁, y₁) * (x₂, y₂) = (x₁ x₂ - y₁ y₂, x₁ y₂ + x₂ y₁)`)
  satisfies all axioms of a field.
- **Proposition 2**: Equipped with the Euclidean modulus `|(x, y)| = √(x² + y²)` and metric
  `d(z₁, z₂) = |z₁ - z₂|`, every Cauchy sequence in `ℂ` converges to a unique limit in `ℂ`.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Field and Metric Completeness of ℂ

Backlink: [[Proof of Algebraic and Metric Completeness of C]]

Formalizes:
- **Proposition 1**: The algebraic structure `ℂ` (modeled explicitly as pairs `(x, y) : ℝ × ℝ`
  with componentwise addition and complex multiplication
  `(x₁, y₁) * (x₂, y₂) = (x₁ x₂ - y₁ y₂, x₁ y₂ + x₂ y₁)`) satisfies all axioms of a field.
- **Proposition 2**: Equipped with the Euclidean modulus `|(x, y)| = √(x² + y²)` and metric
  `d(z₁, z₂) = |z₁ - z₂|`, every Cauchy sequence in `ℂ` converges to a unique limit in `ℂ`.
-/

@[expose] public section

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC

/-! ## Zone 2: Core Definitions -/

/-- Explicit pair representation of `ℂ = ℝ × ℝ`. -/
@[ext]
structure ComplexPair where
  re : ℝ
  im : ℝ

/-- Componentwise addition on `ComplexPair`. -/
def cAdd (z₁ z₂ : ComplexPair) : ComplexPair :=
  ⟨z₁.re + z₂.re, z₁.im + z₂.im⟩

/-- Complex multiplication on `ComplexPair`. -/
def cMul (z₁ z₂ : ComplexPair) : ComplexPair :=
  ⟨z₁.re * z₂.re - z₁.im * z₂.im, z₁.re * z₂.im + z₂.re * z₁.im⟩

/-- Additive identity `(0, 0)`. -/
def cZero : ComplexPair := ⟨0, 0⟩

/-- Multiplicative identity `(1, 0)`. -/
def cOne : ComplexPair := ⟨1, 0⟩

/-- Additive inverse `(-x, -y)`. -/
def cNeg (z : ComplexPair) : ComplexPair := ⟨-z.re, -z.im⟩

/-- Squared Euclidean norm `x² + y²`. -/
def cNormSq (z : ComplexPair) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Multiplicative inverse `(x / (x² + y²), -y / (x² + y²))`. -/
noncomputable def cInv (z : ComplexPair) : ComplexPair :=
  ⟨z.re / cNormSq z, -z.im / cNormSq z⟩

/-- Euclidean modulus `|(x, y)| = √(x² + y²)`. -/
noncomputable def cMod (z : ComplexPair) : ℝ := Real.sqrt (cNormSq z)

/-- Euclidean distance `d(z₁, z₂) = |z₁ - z₂|`. -/
noncomputable def cDist (z₁ z₂ : ComplexPair) : ℝ :=
  cMod (cAdd z₁ (cNeg z₂))

/-- Cauchy sequence predicate in `(ComplexPair, cDist)`. -/
def IsCauchyPair (z : ℕ → ComplexPair) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, n ≥ N → m ≥ N → cDist (z n) (z m) < ε

/-- Convergence predicate in `(ComplexPair, cDist)`. -/
def ConvergesPair (z : ℕ → ComplexPair) (z₀ : ComplexPair) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n : ℕ, n ≥ N → cDist (z n) z₀ < ε

/-! ## Zone 3: Helper Lemmas -/

lemma cNormSq_nonneg (z : ComplexPair) : 0 ≤ cNormSq z := by
  unfold cNormSq
  positivity

lemma cNormSq_pos_of_ne_zero {z : ComplexPair} (hz : z ≠ cZero) : 0 < cNormSq z := by
  unfold cNormSq
  by_contra h
  push Not at h
  have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact hz (ComplexPair.ext h1 h2)

lemma abs_re_le_cMod (z : ComplexPair) : |z.re| ≤ cMod z := by
  unfold cMod cNormSq
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.im])

lemma abs_im_le_cMod (z : ComplexPair) : |z.im| ≤ cMod z := by
  unfold cMod cNormSq
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.re])

lemma cDist_eq_sqrt (z₁ z₂ : ComplexPair) :
    cDist z₁ z₂ = Real.sqrt ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) := by
  unfold cDist cMod cNormSq cAdd cNeg
  ring_nf

/-! ## Zone 4: Main Theorems -/

/-! ### Proposition 1: Field Axioms on `ComplexPair` -/

theorem cAdd_comm (z₁ z₂ : ComplexPair) : cAdd z₁ z₂ = cAdd z₂ z₁ := by
  ext <;> simp [cAdd, add_comm]

theorem cAdd_assoc (z₁ z₂ z₃ : ComplexPair) :
    cAdd (cAdd z₁ z₂) z₃ = cAdd z₁ (cAdd z₂ z₃) := by
  ext <;> simp [cAdd, add_assoc]

theorem cAdd_zero (z : ComplexPair) : cAdd z cZero = z := by
  ext <;> simp [cAdd, cZero]

theorem cAdd_neg (z : ComplexPair) : cAdd z (cNeg z) = cZero := by
  ext <;> simp [cAdd, cNeg, cZero]

theorem cMul_comm (z₁ z₂ : ComplexPair) : cMul z₁ z₂ = cMul z₂ z₁ := by
  ext <;> simp [cMul] <;> ring

theorem cMul_assoc (z₁ z₂ z₃ : ComplexPair) :
    cMul (cMul z₁ z₂) z₃ = cMul z₁ (cMul z₂ z₃) := by
  ext <;> simp [cMul] <;> ring

theorem cMul_one (z : ComplexPair) : cMul z cOne = z := by
  ext <;> simp [cMul, cOne]

theorem cMul_inv {z : ComplexPair} (hz : z ≠ cZero) : cMul z (cInv z) = cOne := by
  have hpos : cNormSq z ≠ 0 := ne_of_gt (cNormSq_pos_of_ne_zero hz)
  ext
  · simp only [cMul, cInv, cOne]
    have hsum : z.re * z.re + z.im * z.im = cNormSq z := by unfold cNormSq; ring
    field_simp [hpos]
    linarith [hsum]
  · simp only [cMul, cInv, cOne]
    field_simp [hpos]
    ring

theorem cLeft_distrib (z₁ z₂ z₃ : ComplexPair) :
    cMul z₁ (cAdd z₂ z₃) = cAdd (cMul z₁ z₂) (cMul z₁ z₃) := by
  ext <;> simp [cMul, cAdd] <;> ring

theorem cOne_ne_cZero : cOne ≠ cZero := by
  intro h
  have : (1 : ℝ) = 0 := congrArg ComplexPair.re h
  norm_num at this

/-! ### Proposition 2: Metric Completeness of `ComplexPair` -/

theorem complexPair_complete (z : ℕ → ComplexPair) (hz : IsCauchyPair z) :
    ∃ z₀ : ComplexPair, ConvergesPair z z₀ := by
  have h_re_cauchy : CauchySeq (fun n => (z n).re) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hz ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    have h := hN n m hn hm
    have hle : |(z n).re - (z m).re| ≤ cDist (z n) (z m) := by
      simpa [cDist, cAdd, cNeg, sub_eq_add_neg] using
        abs_re_le_cMod (cAdd (z n) (cNeg (z m)))
    linarith
  have h_im_cauchy : CauchySeq (fun n => (z n).im) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hz ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Real.dist_eq]
    have h := hN n m hn hm
    have hle : |(z n).im - (z m).im| ≤ cDist (z n) (z m) := by
      simpa [cDist, cAdd, cNeg, sub_eq_add_neg] using
        abs_im_le_cMod (cAdd (z n) (cNeg (z m)))
    linarith
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete h_re_cauchy
  obtain ⟨yStar, hyStar⟩ := cauchySeq_tendsto_of_complete h_im_cauchy
  refine ⟨⟨xStar, yStar⟩, ?_⟩
  intro ε hε
  have hε2 : 0 < ε / Real.sqrt 2 := div_pos hε (Real.sqrt_pos.mpr (by norm_num))
  rw [Metric.tendsto_atTop] at hxStar hyStar
  obtain ⟨N₁, hN₁⟩ := hxStar (ε / Real.sqrt 2) hε2
  obtain ⟨N₂, hN₂⟩ := hyStar (ε / Real.sqrt 2) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 : |(z n).re - xStar| < ε / Real.sqrt 2 := by
    simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : |(z n).im - yStar| < ε / Real.sqrt 2 := by
    simpa [Real.dist_eq] using hN₂ n (le_trans (le_max_right _ _) hn)
  rw [cDist_eq_sqrt]
  have hsq1 : ((z n).re - xStar) ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs ((z n).re - xStar)]
    exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
  have hsq2 : ((z n).im - yStar) ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs ((z n).im - yStar)]
    exact pow_lt_pow_left₀ h2 (abs_nonneg _) (by norm_num)
  have hsum : ((z n).re - xStar) ^ 2 + ((z n).im - yStar) ^ 2 < ε ^ 2 := by
    have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hhalf : (ε / Real.sqrt 2) ^ 2 + (ε / Real.sqrt 2) ^ 2 = ε ^ 2 := by
      rw [div_pow, hsqrt2_sq]
      ring
    linarith
  calc
    Real.sqrt (((z n).re - xStar) ^ 2 + ((z n).im - yStar) ^ 2)
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum
    _ = ε := Real.sqrt_sq (le_of_lt hε)

theorem complexPair_limit_unique (z : ℕ → ComplexPair) (z₁ z₂ : ComplexPair)
    (h₁ : ConvergesPair z z₁) (h₂ : ConvergesPair z z₂) : z₁ = z₂ := by
  by_contra hne
  have hdist_pos : 0 < cDist z₁ z₂ := by
    rw [cDist_eq_sqrt]
    apply Real.sqrt_pos.mpr
    by_contra h
    push Not at h
    have hr : z₁.re - z₂.re = 0 := by
      nlinarith [sq_nonneg (z₁.re - z₂.re), sq_nonneg (z₁.im - z₂.im)]
    have hi : z₁.im - z₂.im = 0 := by
      nlinarith [sq_nonneg (z₁.re - z₂.re), sq_nonneg (z₁.im - z₂.im)]
    exact hne (ComplexPair.ext (sub_eq_zero.mp hr) (sub_eq_zero.mp hi))
  set ε := cDist z₁ z₂ / 2 with hε_def
  have hε : 0 < ε := by linarith
  obtain ⟨N₁, hN₁⟩ := h₁ ε hε
  obtain ⟨N₂, hN₂⟩ := h₂ ε hε
  let n := max N₁ N₂
  have d1 : cDist (z n) z₁ < ε := hN₁ n (le_max_left _ _)
  have d2 : cDist (z n) z₂ < ε := hN₂ n (le_max_right _ _)
  -- Triangle inequality via `ℂ`
  have htri : cDist z₁ z₂ ≤ cDist (z n) z₁ + cDist (z n) z₂ := by
    let w₁ : ℂ := ⟨z₁.re, z₁.im⟩
    let w₂ : ℂ := ⟨z₂.re, z₂.im⟩
    let wn : ℂ := ⟨(z n).re, (z n).im⟩
    have hc : ∀ a b : ComplexPair,
        cDist a b = dist (⟨a.re, a.im⟩ : ℂ) ⟨b.re, b.im⟩ := by
      intro a b
      rw [cDist_eq_sqrt, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      simp [sub_eq_add_neg, sq]
    rw [hc z₁ z₂, hc (z n) z₁, hc (z n) z₂]
    calc
      dist w₁ w₂ ≤ dist w₁ wn + dist wn w₂ := dist_triangle w₁ wn w₂
      _ = dist wn w₁ + dist wn w₂ := by rw [dist_comm w₁ wn]
  linarith

/-! ## Zone 5: Non-Vacuity Witnesses -/

/-- Non-vacuity witness for Proposition 1: `i = (0, 1)` satisfies `i * i = -1`. -/
theorem nonvacuity_witness_imag_unit :
    cMul ⟨0, 1⟩ ⟨0, 1⟩ = cNeg cOne := by
  ext <;> simp [cMul, cNeg, cOne]

/-- Non-vacuity witness for Proposition 2: the constant sequence `n ↦ (1, 0)` is Cauchy
and converges. -/
theorem nonvacuity_witness_complete :
    ∃ z₀ : ComplexPair, ConvergesPair (fun _ => cOne) z₀ := by
  apply complexPair_complete
  intro ε hε
  refine ⟨0, fun n m _ _ => ?_⟩
  rw [cDist_eq_sqrt]
  simp [cOne, hε]

/-! ## Zone 6: Sensitivity Counterexample -/

/-- Dropping the nonzero hypothesis in `cMul_inv` is false: `(0, 0) * cInv (0, 0) ≠ (1, 0)`. -/
theorem sensitivity_zero_not_invertible :
    cMul cZero (cInv cZero) ≠ cOne := by
  intro h
  have := congrArg ComplexPair.re h
  simp [cMul, cZero, cInv, cOne] at this

/-! ## Zone 7: Exported Summary -/

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.FieldAndMetricCompletenessC
