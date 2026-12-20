-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Monotonicity and Differential Inequalities
# Target: Theorem: Young's Conjugate Inequality
# Markdown Proof: [[Proof of Young's Conjugate Inequality]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `a b p q : ℝ`, `ha : 0 < a`, `hb : 0 < b`, `hp0 : p ≠ 0`, `hp1 : p ≠ 1`,
  `hq0 : q ≠ 0`, `hq1 : q ≠ 1`, and `hconj : 1 / p + 1 / q = 1`.
  Proposition 1 assumes `hp : 1 < p` and proves `a ^ (1 / p) * b ^ (1 / q) ≤ a / p + b / q`
  with equality iff `a = b`.
  Proposition 2 assumes `hp : p < 1` (with `hp0 : p ≠ 0`) and proves
  `a / p + b / q ≤ a ^ (1 / p) * b ^ (1 / q)` with equality iff `a = b`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 4: Helper Lemmas (Generalized Power-Bernoulli Differential Inequality)
private lemma generalized_power_bernoulli_nonpos
    {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) :
    x ^ α - α * x + α - 1 ≤ 0 ∧ (x ^ α - α * x + α - 1 = 0 ↔ x = 1) := by
  let φ : ℝ → ℝ := fun t => t ^ α - α * t + α - 1
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (α * (t ^ (α - 1) - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have h2 : HasDerivAt (fun s : ℝ => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h3 : HasDerivAt (fun s : ℝ => s ^ α - α * s + α - 1)
        (α * t ^ (α - 1) - α) t := by
      simpa using (h1.sub h2).add_const (α - 1)
    convert h3 using 1
    ring
  have hφ1 : φ 1 = 0 := by
    simp [φ]
  have hstrictMono : StrictMonoOn φ (Set.Ioc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
    · intro t ht
      exact (hderiv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hderiv t ht.1).deriv]
      have hpow : 1 < t ^ (α - 1) := by
        have h1 : (1 : ℝ) ^ (α - 1) < t ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg ht.1 ht.2 (by linarith)
        simpa using h1
      exact mul_pos hα0 (sub_pos.mpr hpow)
  have hstrictAnti : StrictAntiOn φ (Set.Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 1)
    · intro t ht
      have htpos : t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one ht)
      exact (hderiv t htpos).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans zero_lt_one ht)
      rw [(hderiv t htpos).deriv]
      have hpow : t ^ (α - 1) < 1 := by
        have h1 : t ^ (α - 1) < (1 : ℝ) ^ (α - 1) :=
          Real.rpow_lt_rpow_of_neg zero_lt_one ht (by linarith)
        simpa using h1
      exact mul_neg_of_pos_of_neg hα0 (sub_neg.mpr hpow)
  constructor
  · rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have : φ x < φ 1 := hstrictMono ⟨hx, le_of_lt hlt⟩ ⟨zero_lt_one, le_rfl⟩ hlt
      dsimp [φ] at this
      linarith
    · simp
    · have : φ x < φ 1 :=
        hstrictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
      dsimp [φ] at this
      linarith
  · constructor
    · intro heq
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · exfalso
        have : φ x < φ 1 := hstrictMono ⟨hx, le_of_lt hlt⟩ ⟨zero_lt_one, le_rfl⟩ hlt
        linarith
      · rfl
      · exfalso
        have : φ x < φ 1 :=
          hstrictAnti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
        linarith
    · intro rfl
      simp

private lemma generalized_power_bernoulli_nonneg
    {α x : ℝ} (hα : α < 0 ∨ 1 < α) (hx : 0 < x) :
    0 ≤ x ^ α - α * x + α - 1 ∧ (x ^ α - α * x + α - 1 = 0 ↔ x = 1) := by
  let φ : ℝ → ℝ := fun t => t ^ α - α * t + α - 1
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (α * (t ^ (α - 1) - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ α) (α * t ^ (α - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    have h2 : HasDerivAt (fun s : ℝ => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h3 : HasDerivAt (fun s : ℝ => s ^ α - α * s + α - 1)
        (α * t ^ (α - 1) - α) t := by
      simpa using (h1.sub h2).add_const (α - 1)
    convert h3 using 1
    ring
  have hφ1 : φ 1 = 0 := by
    simp [φ]
  have hstrictAnti : StrictAntiOn φ (Set.Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    · intro t ht
      exact (hderiv t ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hderiv t ht.1).deriv]
      rcases hα with hαneg | hαgt1
      · have hpow : 1 < t ^ (α - 1) := by
          have h1 : (1 : ℝ) ^ (α - 1) < t ^ (α - 1) :=
            Real.rpow_lt_rpow_of_neg ht.1 ht.2 (by linarith)
          simpa using h1
        exact mul_neg_of_neg_of_pos hαneg (sub_pos.mpr hpow)
      · have hpow : t ^ (α - 1) < 1 := by
          have h1 : t ^ (α - 1) < (1 : ℝ) ^ (α - 1) :=
            Real.rpow_lt_rpow ht.1.le ht.2 (by linarith)
          simpa using h1
        exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hpow)
  have hstrictMono : StrictMonoOn φ (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro t ht
      have htpos : t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one ht)
      exact (hderiv t htpos).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : t ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans zero_lt_one ht)
      rw [(hderiv t htpos).deriv]
      rcases hα with hαneg | hαgt1
      · have hpow : t ^ (α - 1) < 1 := by
          have h1 : t ^ (α - 1) < (1 : ℝ) ^ (α - 1) :=
            Real.rpow_lt_rpow_of_neg zero_lt_one ht (by linarith)
          simpa using h1
        exact mul_pos_of_neg_of_neg hαneg (sub_neg.mpr hpow)
      · have hpow : 1 < t ^ (α - 1) := by
          have h1 : (1 : ℝ) ^ (α - 1) < t ^ (α - 1) :=
            Real.rpow_lt_rpow zero_le_one ht (by linarith)
          simpa using h1
        exact mul_pos (by linarith) (sub_pos.mpr hpow)
  constructor
  · rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · have : φ 1 < φ x := hstrictAnti ⟨hx, le_of_lt hlt⟩ ⟨zero_lt_one, le_rfl⟩ hlt
      dsimp [φ] at this
      linarith
    · simp
    · have : φ 1 < φ x :=
        hstrictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
      dsimp [φ] at this
      linarith
  · constructor
    · intro heq
      rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · exfalso
        have : φ 1 < φ x := hstrictAnti ⟨hx, le_of_lt hlt⟩ ⟨zero_lt_one, le_rfl⟩ hlt
        linarith
      · rfl
      · exfalso
        have : φ 1 < φ x :=
          hstrictMono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
        linarith
    · intro rfl
      simp

private lemma young_identity
    {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hconj : 1 / p + 1 / q = 1) :
    let α := 1 / p
    let x := a / b
    b * (x ^ α - α * x + α - 1) = a ^ (1 / p) * b ^ (1 / q) - a / p - b / q := by
  intro α x
  have h1α : 1 - α = 1 / q := by
    dsimp [α]
    linarith
  have hpow : b * (a / b) ^ α = a ^ α * b ^ (1 - α) := by
    rw [Real.div_rpow ha.le hb.le]
    have hbp : b ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hb α)
    rw [Real.rpow_sub hb, Real.rpow_one]
    field_simp [hbp]
  have hmul : b * (α * (a / b)) = a / p := by
    dsimp [α]
    field_simp [ne_of_gt hb]
  have hsub : b * (α - 1) = -(b / q) := by
    have : α - 1 = -(1 / q) := by linarith
    rw [this]
    ring
  calc
    b * ((a / b) ^ α - α * (a / b) + α - 1)
        = b * (a / b) ^ α - b * (α * (a / b)) + b * (α - 1) := by ring
    _ = a ^ α * b ^ (1 - α) - a / p + -(b / q) := by rw [hpow, hmul, hsub]
    _ = a ^ (1 / p) * b ^ (1 / q) - a / p - b / q := by
          rw [h1α]
          dsimp [α]
          ring

-- Zone 5: Primary Target Theorems (Proposition 1 and Proposition 2)
/--
**Young's Conjugate Inequality (Proposition 1: `p > 1`).**
For positive reals `a, b` and conjugate exponents `p, q` with `1/p + 1/q = 1` and `p > 1`,
`a^(1/p) * b^(1/q) ≤ a/p + b/q`, with equality if and only if `a = b`.
-/
theorem youngs_conjugate_inequality_gt_one
    (a b p q : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hp0 : p ≠ 0)
    (hp1 : p ≠ 1)
    (hq0 : q ≠ 0)
    (hq1 : q ≠ 1)
    (hconj : 1 / p + 1 / q = 1)
    (hp : 1 < p) :
    a ^ (1 / p) * b ^ (1 / q) ≤ a / p + b / q ∧
      (a ^ (1 / p) * b ^ (1 / q) = a / p + b / q ↔ a = b) := by
  have _ : p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 := ⟨hp0, hp1, hq0, hq1⟩
  have hα0 : 0 < 1 / p := by positivity
  have hα1 : 1 / p < 1 := (div_lt_one (by linarith)).mpr hp
  have hx : 0 < a / b := div_pos ha hb
  obtain ⟨hle, heq⟩ := generalized_power_bernoulli_nonpos hα0 hα1 hx
  have hid := young_identity ha hb hconj
  constructor
  · have hmul : b * ((a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hb.le hle
    rw [hid] at hmul
    linarith
  · constructor
    · intro h
      have hmul : b * ((a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1) = 0 := by
        rw [hid]
        linarith
      have hzero : (a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hb)
      have hx1 : a / b = 1 := heq.mp hzero
      exact (div_eq_one_iff_eq (ne_of_gt hb)).mp hx1
    · intro hab
      subst hab
      have hx1 : a / a = 1 := div_self (ne_of_gt ha)
      have hzero : (a / a) ^ (1 / p) - 1 / p * (a / a) + 1 / p - 1 = 0 := heq.mpr hx1
      have hmul : a * ((a / a) ^ (1 / p) - 1 / p * (a / a) + 1 / p - 1) = 0 := by
        rw [hzero, mul_zero]
      rw [hid] at hmul
      linarith

/--
**Young's Conjugate Inequality (Proposition 2: `p < 1, p ≠ 0`).**
For positive reals `a, b` and conjugate exponents `p, q` with `1/p + 1/q = 1` and `p < 1, p ≠ 0`,
`a/p + b/q ≤ a^(1/p) * b^(1/q)`, with equality if and only if `a = b`.
-/
theorem youngs_conjugate_inequality_lt_one
    (a b p q : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (hp0 : p ≠ 0)
    (hp1 : p ≠ 1)
    (hq0 : q ≠ 0)
    (hq1 : q ≠ 1)
    (hconj : 1 / p + 1 / q = 1)
    (hp : p < 1) :
    a / p + b / q ≤ a ^ (1 / p) * b ^ (1 / q) ∧
      (a ^ (1 / p) * b ^ (1 / q) = a / p + b / q ↔ a = b) := by
  have _ : p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 := ⟨hp1, hq0, hq1⟩
  have hα : 1 / p < 0 ∨ 1 < 1 / p := by
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · left; exact div_neg_of_pos_of_neg zero_lt_one hneg
    · right; exact (one_lt_div hpos).mpr hp
  have hx : 0 < a / b := div_pos ha hb
  obtain ⟨hge, heq⟩ := generalized_power_bernoulli_nonneg hα hx
  have hid := young_identity ha hb hconj
  constructor
  · have hmul : 0 ≤ b * ((a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1) :=
      mul_nonneg hb.le hge
    rw [hid] at hmul
    linarith
  · constructor
    · intro h
      have hmul : b * ((a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1) = 0 := by
        rw [hid]
        linarith
      have hzero : (a / b) ^ (1 / p) - 1 / p * (a / b) + 1 / p - 1 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hb)
      have hx1 : a / b = 1 := heq.mp hzero
      exact (div_eq_one_iff_eq (ne_of_gt hb)).mp hx1
    · intro hab
      subst hab
      have hx1 : a / a = 1 := div_self (ne_of_gt ha)
      have hzero : (a / a) ^ (1 / p) - 1 / p * (a / a) + 1 / p - 1 = 0 := heq.mpr hx1
      have hmul : a * ((a / a) ^ (1 / p) - 1 / p * (a / a) + 1 / p - 1) = 0 := by
        rw [hzero, mul_zero]
      rw [hid] at hmul
      linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `youngs_conjugate_inequality_gt_one` and
`youngs_conjugate_inequality_lt_one` are jointly satisfiable by distinct positive reals.
-/
lemma youngs_conjugate_inequality_witness :
    (∃ (a b p q : ℝ),
      0 < a ∧ 0 < b ∧ p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      1 / p + 1 / q = 1 ∧ 1 < p ∧ a ≠ b) ∧
    (∃ (a b p q : ℝ),
      0 < a ∧ 0 < b ∧ p ≠ 0 ∧ p ≠ 1 ∧ q ≠ 0 ∧ q ≠ 1 ∧
      1 / p + 1 / q = 1 ∧ p < 1 ∧ a ≠ b) := by
  constructor
  · exact ⟨1, 4, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1 / 2, -1, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.youngs_conjugate_inequality_gt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms youngs_conjugate_inequality_gt_one

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.youngs_conjugate_inequality_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms youngs_conjugate_inequality_lt_one

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.youngs_conjugate_inequality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms youngs_conjugate_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
