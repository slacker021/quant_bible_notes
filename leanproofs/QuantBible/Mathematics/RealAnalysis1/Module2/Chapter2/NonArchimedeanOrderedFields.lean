-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Proposition 1: Non-Archimedean Ordering on the Rational Function Field `ℚ(x)`
# Markdown Proof: [[Proof of Non-Archimedean Ordering Fields]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The field `ℚ(x)` is represented canonically by `FractionRing (Polynomial ℚ)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
Defines the positivity cone `P ⊂ ℚ(x)` on the field of rational functions
`FractionRing (Polynomial ℚ)`: a rational function `r = P / Q` belongs to the
positivity cone if and only if the product of the leading coefficients of `P` and `Q`
is strictly positive in `ℚ`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7).
-/
def ratFuncPos (r : FractionRing (Polynomial ℚ)) : Prop :=
  ∃ (p q : Polynomial ℚ),
    q ≠ 0 ∧
    r = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p /
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q ∧
    0 < p.leadingCoeff * q.leadingCoeff

/--
Verifies that the leading-coefficient positivity condition is independent of the
chosen fraction representation `r = p / q`.
-/
lemma ratFuncPos_iff_of_eq
    (r : FractionRing (Polynomial ℚ))
    (p q : Polynomial ℚ)
    (hq : q ≠ 0)
    (hr : r = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p /
              algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q) :
    ratFuncPos r ↔ 0 < p.leadingCoeff * q.leadingCoeff := by
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  have h_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) _
  constructor
  · rintro ⟨p', q', hq', hr', h_pos'⟩
    have hq_ne : ι q ≠ 0 := by
      intro h0
      exact hq (h_inj (by simpa using h0))
    have hq'_ne : ι q' ≠ 0 := by
      intro h0
      exact hq' (h_inj (by simpa using h0))
    have h_div_eq : ι p / ι q = ι p' / ι q' := hr.symm.trans hr'
    have h_cross_frac : ι (p * q') = ι (p' * q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hq_ne hq'_ne).mp h_div_eq
    have h_cross : p * q' = p' * q := h_inj h_cross_frac
    have h_lc_eq : p.leadingCoeff * q'.leadingCoeff = p'.leadingCoeff * q.leadingCoeff := by
      rw [← Polynomial.leadingCoeff_mul, ← Polynomial.leadingCoeff_mul, h_cross]
    have h_prod_eq :
        (p.leadingCoeff * q.leadingCoeff) * (q'.leadingCoeff) ^ 2 =
          (p'.leadingCoeff * q'.leadingCoeff) * (q.leadingCoeff) ^ 2 := by
      calc
        (p.leadingCoeff * q.leadingCoeff) * (q'.leadingCoeff) ^ 2
          = (p.leadingCoeff * q'.leadingCoeff) * q.leadingCoeff * q'.leadingCoeff := by ring
        _ = (p'.leadingCoeff * q.leadingCoeff) * q.leadingCoeff * q'.leadingCoeff := by rw [h_lc_eq]
        _ = (p'.leadingCoeff * q'.leadingCoeff) * (q.leadingCoeff) ^ 2 := by ring
    have hq_lc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hq'_lc_ne : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'
    have hq_sq_pos : 0 < (q.leadingCoeff) ^ 2 := sq_pos_of_ne_zero hq_lc_ne
    have hq'_sq_pos : 0 < (q'.leadingCoeff) ^ 2 := sq_pos_of_ne_zero hq'_lc_ne
    have h_rhs_pos : 0 < (p'.leadingCoeff * q'.leadingCoeff) * (q.leadingCoeff) ^ 2 :=
      mul_pos h_pos' hq_sq_pos
    have h_lhs_pos : 0 < (p.leadingCoeff * q.leadingCoeff) * (q'.leadingCoeff) ^ 2 := by
      rw [h_prod_eq]
      exact h_rhs_pos
    exact pos_of_mul_pos_left h_lhs_pos (le_of_lt hq'_sq_pos)
  · intro h_pos
    exact ⟨p, q, hq, hr, h_pos⟩

/--
Verifies that `ratFuncPos` reduces to the standard strict positivity `0 < q`
on constant rational functions `q ∈ ℚ`.
-/
lemma ratFuncPos_ratCast_bridge (q : ℚ) :
    ratFuncPos (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (Polynomial.C q)) ↔
      0 < q := by
  have h_eq :
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (Polynomial.C q) =
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (Polynomial.C q) /
        algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) 1 := by
    simp
  rw [ratFuncPos_iff_of_eq _ (Polynomial.C q) 1 one_ne_zero h_eq]
  simp

-- Zone 4: Private Algebraic Helper Lemmas

/--
Extracts a polynomial fraction representation `r = ι p / ι q` with `q ≠ 0`
for any element `r` of `FractionRing (Polynomial ℚ)`.
-/
private lemma exists_poly_fraction (r : FractionRing (Polynomial ℚ)) :
    ∃ (p q : Polynomial ℚ),
      q ≠ 0 ∧
      r = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p /
          algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q := by
  obtain ⟨⟨p, q, hq⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) r
  have hq_ne : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hq_img_ne : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q ≠ 0 := by
    intro h0
    exact hq_ne (IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (by simpa using h0))
  refine ⟨p, q, hq_ne, ?_⟩
  exact eq_div_of_mul_eq hq_img_ne hr

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes trichotomy for the positivity cone `ratFuncPos`: every rational function
`r ∈ ℚ(x)` satisfies precisely one of `r = 0`, `ratFuncPos r`, or `ratFuncPos (-r)`.
-/
theorem ratFuncPos_trichotomy
    (r : FractionRing (Polynomial ℚ)) :
    (r = 0 ∧ ¬ ratFuncPos r ∧ ¬ ratFuncPos (-r)) ∨
    (r ≠ 0 ∧ ratFuncPos r ∧ ¬ ratFuncPos (-r)) ∨
    (r ≠ 0 ∧ ¬ ratFuncPos r ∧ ratFuncPos (-r)) := by
  obtain ⟨p, q, hq, hr⟩ := exists_poly_fraction r
  have h_neg_eq :
      -r = algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (-p) /
           algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q := by
    rw [hr, map_neg, neg_div]
  have h_pos_iff := ratFuncPos_iff_of_eq r p q hq hr
  have h_neg_iff := ratFuncPos_iff_of_eq (-r) (-p) q hq h_neg_eq
  rw [Polynomial.leadingCoeff_neg, neg_mul] at h_neg_iff
  by_cases hp : p = 0
  · left
    have hr0 : r = 0 := by rw [hr, hp, map_zero, zero_div]
    refine ⟨hr0, ?_, ?_⟩
    · rw [h_pos_iff, hp, Polynomial.leadingCoeff_zero, zero_mul]
      exact lt_irrefl 0
    · rw [h_neg_iff, hp, Polynomial.leadingCoeff_zero, zero_mul, neg_zero]
      exact lt_irrefl 0
  · have hr_ne : r ≠ 0 := by
      intro h0
      rw [hr] at h0
      have hq_ne : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q ≠ 0 := by
        intro hq0
        exact hq (IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (by simpa using hq0))
      have hp0 : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hq_ne
      exact hp (IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (by simpa using hp0))
    have h_prod_ne : p.leadingCoeff * q.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)
    rcases lt_or_gt_of_ne h_prod_ne with h_lt | h_gt
    · right; right
      exact ⟨hr_ne, fun h => not_lt_of_gt h_lt (h_pos_iff.mp h), h_neg_iff.mpr (by linarith)⟩
    · right; left
      exact ⟨hr_ne, h_pos_iff.mpr h_gt, fun h => by linarith [h_neg_iff.mp h]⟩

/--
Establishes closure of the positivity cone `ratFuncPos` under addition.
-/
theorem ratFuncPos_add
    (r₁ r₂ : FractionRing (Polynomial ℚ))
    (h₁ : ratFuncPos r₁)
    (h₂ : ratFuncPos r₂) :
    ratFuncPos (r₁ + r₂) := by
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  obtain ⟨p₁, q₁, hq₁, hr₁, hpos₁⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, hr₂, hpos₂⟩ := h₂
  -- Milestone 1: Normalize denominators to have strictly positive leading coefficients.
  have h_norm : ∀ (p q : Polynomial ℚ), q ≠ 0 → 0 < p.leadingCoeff * q.leadingCoeff →
      ∃ (p' q' : Polynomial ℚ), q' ≠ 0 ∧ ι p / ι q = ι p' / ι q' ∧
        0 < p'.leadingCoeff ∧ 0 < q'.leadingCoeff := by
    intro p q hq hpos
    have hq_lc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    rcases lt_or_gt_of_ne hq_lc_ne with hq_neg | hq_pos
    · refine ⟨-p, -q, neg_ne_zero.mpr hq, ?_, ?_, ?_⟩
      · rw [map_neg, map_neg, neg_div_neg_eq]
      · rw [Polynomial.leadingCoeff_neg]
        nlinarith
      · rw [Polynomial.leadingCoeff_neg]
        linarith
    · exact ⟨p, q, hq, rfl, pos_of_mul_pos_left hpos (le_of_lt hq_pos), hq_pos⟩
  obtain ⟨a₁, b₁, hb₁, h_eq₁, ha₁_pos, hb₁_pos⟩ := h_norm p₁ q₁ hq₁ hpos₁
  obtain ⟨a₂, b₂, hb₂, h_eq₂, ha₂_pos, hb₂_pos⟩ := h_norm p₂ q₂ hq₂ hpos₂
  have h_inj : Function.Injective ι :=
    IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  have hb₁_img : ι b₁ ≠ 0 := fun h0 => hb₁ (h_inj (by simpa using h0))
  have hb₂_img : ι b₂ ≠ 0 := fun h0 => hb₂ (h_inj (by simpa using h0))
  -- Milestone 2: Express `r₁ + r₂ = (a₁ * b₂ + a₂ * b₁) / (b₁ * b₂)` and inspect leading coefficients.
  have h_sum_eq : r₁ + r₂ = ι (a₁ * b₂ + a₂ * b₁) / ι (b₁ * b₂) := by
    rw [hr₁, hr₂, h_eq₁, h_eq₂, map_add, map_mul, map_mul, map_mul]
    rw [div_add_div _ _ hb₁_img hb₂_img]
    ring
  rw [ratFuncPos_iff_of_eq _ (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂) h_sum_eq]
  have h_den_pos : 0 < (b₁ * b₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_pos hb₁_pos hb₂_pos
  have h_t1_pos : 0 < (a₁ * b₂).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_pos ha₁_pos hb₂_pos
  have h_t2_pos : 0 < (a₂ * b₁).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_pos ha₂_pos hb₁_pos
  have h_num_pos : 0 < (a₁ * b₂ + a₂ * b₁).leadingCoeff := by
    rcases lt_trichotomy (a₁ * b₂).degree (a₂ * b₁).degree with h_lt | h_eq | h_gt
    · rw [Polynomial.leadingCoeff_add_of_degree_lt h_lt]
      exact h_t2_pos
    · have h_sum_ne : (a₁ * b₂).leadingCoeff + (a₂ * b₁).leadingCoeff ≠ 0 := by linarith
      rw [Polynomial.leadingCoeff_add_of_degree_eq h_eq h_sum_ne]
      linarith
    · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt h_gt]
      exact h_t1_pos
  exact mul_pos h_num_pos h_den_pos

/--
Establishes closure of the positivity cone `ratFuncPos` under multiplication.
-/
theorem ratFuncPos_mul
    (r₁ r₂ : FractionRing (Polynomial ℚ))
    (h₁ : ratFuncPos r₁)
    (h₂ : ratFuncPos r₂) :
    ratFuncPos (r₁ * r₂) := by
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  obtain ⟨p₁, q₁, hq₁, hr₁, hpos₁⟩ := h₁
  obtain ⟨p₂, q₂, hq₂, hr₂, hpos₂⟩ := h₂
  have h_prod_eq : r₁ * r₂ = ι (p₁ * p₂) / ι (q₁ * q₂) := by
    rw [hr₁, hr₂, map_mul, map_mul, div_mul_div_comm]
  rw [ratFuncPos_iff_of_eq _ (p₁ * p₂) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) h_prod_eq]
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
  have h_rearr :
      p₁.leadingCoeff * p₂.leadingCoeff * (q₁.leadingCoeff * q₂.leadingCoeff) =
        (p₁.leadingCoeff * q₁.leadingCoeff) * (p₂.leadingCoeff * q₂.leadingCoeff) := by ring
  rw [h_rearr]
  exact mul_pos hpos₁ hpos₂

/--
Establishes that `ℚ(x)` under `ratFuncPos` is non-Archimedean: the indeterminate `X`
strictly exceeds every natural multiple `k · 1` (i.e., `X - k ∈ P` for all `k : ℕ`),
and equivalently `1 / X` is a strictly positive infinitesimal (`0 < 1 / X < 1 / k`
for all `k ≥ 1`).
-/
theorem ratFunc_non_archimedean :
    let x : FractionRing (Polynomial ℚ) :=
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) Polynomial.X
    (∀ k : ℕ, ratFuncPos (x - (k : FractionRing (Polynomial ℚ)))) ∧
    (∀ k : ℕ, 1 ≤ k →
      ratFuncPos x⁻¹ ∧ ratFuncPos ((k : FractionRing (Polynomial ℚ))⁻¹ - x⁻¹)) := by
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  have h_inj : Function.Injective ι :=
    IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  let x : FractionRing (Polynomial ℚ) := ι Polynomial.X
  have hx_ne : x ≠ 0 := by
    intro h0
    have : (Polynomial.X : Polynomial ℚ) = 0 := h_inj (by simpa [x] using h0)
    exact Polynomial.X_ne_zero this
  -- Milestone 1: Prove `X - k ∈ P` for every `k : ℕ`.
  have h_gt_nat : ∀ k : ℕ, ratFuncPos (x - (k : FractionRing (Polynomial ℚ))) := by
    intro k
    have h_eq : x - (k : FractionRing (Polynomial ℚ)) = ι (Polynomial.X - Polynomial.C (k : ℚ)) / ι 1 := by
      simp [x]
    rw [ratFuncPos_iff_of_eq _ (Polynomial.X - Polynomial.C (k : ℚ)) 1 one_ne_zero h_eq]
    have h_deg_lt : (Polynomial.C (-(k : ℚ))).degree < (Polynomial.X : Polynomial ℚ).degree := by
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have h_lc : (Polynomial.X - Polynomial.C (k : ℚ)).leadingCoeff = 1 := by
      rw [sub_eq_add_neg, ← map_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt h_deg_lt,
        Polynomial.leadingCoeff_X]
    rw [h_lc, Polynomial.leadingCoeff_one]
    norm_num
  -- Milestone 2: Deduce `0 < 1 / X < 1 / k` for every `k ≥ 1`.
  refine ⟨h_gt_nat, ?_⟩
  intro k hk
  have hx_inv_pos : ratFuncPos x⁻¹ := by
    have h_eq : x⁻¹ = ι 1 / ι Polynomial.X := by
      simp [x, one_div]
    rw [ratFuncPos_iff_of_eq _ 1 Polynomial.X Polynomial.X_ne_zero h_eq]
    simp
  refine ⟨hx_inv_pos, ?_⟩
  have hk_ne_nat : (k : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hk))
  have hk_ne : (k : FractionRing (Polynomial ℚ)) ≠ 0 := by
    have h_cast : (k : FractionRing (Polynomial ℚ)) = ι (Polynomial.C (k : ℚ)) := by simp
    rw [h_cast]
    intro h0
    have : Polynomial.C (k : ℚ) = 0 := h_inj (by simpa using h0)
    exact hk_ne_nat (Polynomial.C_eq_zero.mp this)
  have hk_inv_pos : ratFuncPos (k : FractionRing (Polynomial ℚ))⁻¹ := by
    have h_eq : (k : FractionRing (Polynomial ℚ))⁻¹ = ι 1 / ι (Polynomial.C (k : ℚ)) := by
      simp [one_div]
    rw [ratFuncPos_iff_of_eq _ 1 (Polynomial.C (k : ℚ)) (Polynomial.C_ne_zero.mpr hk_ne_nat) h_eq]
    rw [Polynomial.leadingCoeff_one, Polynomial.leadingCoeff_C, one_mul]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have h_diff_eq : (k : FractionRing (Polynomial ℚ))⁻¹ - x⁻¹ =
      (x - (k : FractionRing (Polynomial ℚ))) * (k : FractionRing (Polynomial ℚ))⁻¹ * x⁻¹ := by
    field_simp [hk_ne, hx_ne]
  change ratFuncPos ((k : FractionRing (Polynomial ℚ))⁻¹ - x⁻¹)
  rw [h_diff_eq]
  exact ratFuncPos_mul _ _ (ratFuncPos_mul _ _ (h_gt_nat k) hk_inv_pos) hx_inv_pos

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `ratFuncPos` admits distinct non-zero positive elements `1` and `X`.
-/
lemma ratFuncPos_witness :
    ∃ r₁ r₂ : FractionRing (Polynomial ℚ),
      ratFuncPos r₁ ∧
      ratFuncPos r₂ ∧
      r₁ ≠ r₂ := by
  let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
  refine ⟨ι 1, ι Polynomial.X, ?_, ?_, ?_⟩
  · have h := ratFuncPos_ratCast_bridge 1
    simpa using h.mpr (by norm_num)
  · have h := ratFunc_non_archimedean.1 0
    simpa using h
  · intro h_eq
    have h_poly : (1 : Polynomial ℚ) = Polynomial.X := IsFractionRing.injective (Polynomial ℚ) _ h_eq
    have h_deg : (1 : Polynomial ℚ).natDegree = (Polynomial.X : Polynomial ℚ).natDegree :=
      congr_arg Polynomial.natDegree h_poly
    simp at h_deg

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_iff_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_iff_of_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_ratCast_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_ratCast_bridge

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_trichotomy

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_add

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_mul

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFunc_non_archimedean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFunc_non_archimedean

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ratFuncPos_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratFuncPos_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
