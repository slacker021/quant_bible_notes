-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Rat.Denumerable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Countable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IrrationalityOfSqrtTwo

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 4 - Cardinality and Countability
# Target: Theorem: Uncountability and Continuum Cardinality of the Irrational Numbers
# Markdown Proof: [[Proof of the Uncountability of the Irrational Numbers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.4 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown sequence `s_n := n * √2` indexed over `{1, 2, 3, ...}` is represented
  over zero-indexed `ℕ` as `((n + 1 : ℕ) : ℝ) * Real.sqrt 2`, and the odd/even index
  shift into `2n - 1` and `2n` correspondingly becomes `2 * n` and `2 * n + 1`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
Enumerates the countably infinite sequence of positive integer multiples of `√2`,
indexed over zero-based natural numbers as `(n + 1) * √2`.
-/
private noncomputable def irratSeq (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.sqrt 2

/--
Establishes that `irratSeq` is injective because `√2` is strictly positive.
-/
private lemma irratSeq_injective : Function.Injective irratSeq := by
  intro m n h_eq
  have h_sqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_sqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt h_sqrt_pos
  have h_cast : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    exact mul_right_cancel₀ h_sqrt_ne h_eq
  have h_nat : m + 1 = n + 1 := Nat.cast_injective h_cast
  omega

/--
Establishes that every term of `irratSeq` is irrational by invoking the irrationality
of `√2` from Module 2, Chapter 2.
-/
private lemma irratSeq_irrational (n : ℕ) : Irrational (irratSeq n) := by
  intro h_mem
  obtain ⟨r, hr⟩ := h_mem
  have h_sqrt_eq : Real.sqrt 2 = ((r / (n + 1 : ℚ) : ℚ) : ℝ) := by
    have h_mul : ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 = (r : ℝ) := by
      simpa [irratSeq] using hr.symm
    have h_den_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    rw [eq_div_iff h_den_ne]
    simpa [mul_comm, Nat.cast_add, Nat.cast_one] using h_mul
  have h_rat : ¬ Irrational (Real.sqrt 2) := by
    intro h_irr
    exact h_irr ⟨r / (n + 1 : ℚ), h_sqrt_eq.symm⟩
  exact h_rat QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sqrt_two_irrational

/--
Establishes that the range of `irratSeq` is disjoint from the set of rational numbers.
-/
private lemma irratSeq_disjoint_rat :
    Disjoint (Set.range ((↑) : ℚ → ℝ)) (Set.range irratSeq) := by
  rw [Set.disjoint_left]
  rintro x hx_rat ⟨n, rfl⟩
  exact irratSeq_irrational n hx_rat

/--
Establishes that the real line partitions into the rationals, the range of `irratSeq`,
and the remaining irrationals.
-/
private lemma real_partition_union :
    Set.range ((↑) : ℚ → ℝ) ∪ Set.range irratSeq ∪
      ((Set.range ((↑) : ℚ → ℝ))ᶜ \ Set.range irratSeq) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ, iff_true]
  by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
  · left; left; exact hq
  · by_cases hs : x ∈ Set.range irratSeq
    · left; right; exact hs
    · right; exact ⟨hq, hs⟩

-- Zone 5: Primary Target Theorems (Late Transcendental Derivation)
/--
Establishes that the set of irrational numbers `ℝ \ ℚ` is uncountable by assuming
countability, combining with the countability of `ℚ` to express `ℝ` as a union of
two countable sets, and contradicting the uncountability of `ℝ`.
-/
theorem irrationals_uncountable :
    ¬ ((Set.range ((↑) : ℚ → ℝ))ᶜ).Countable := by
  intro h_irr_countable
  -- Milestone 1: Express ℝ as the union of the rationals and the irrationals.
  have h_partition :
      Set.range ((↑) : ℚ → ℝ) ∪ (Set.range ((↑) : ℚ → ℝ))ᶜ = Set.univ :=
    Set.union_compl_self _
  -- Milestone 2: Both pieces of the partition are countable.
  have h_rat_countable : (Set.range ((↑) : ℚ → ℝ)).Countable :=
    Set.countable_range ((↑) : ℚ → ℝ)
  -- Milestone 3: The union of two countable sets is countable, making ℝ countable.
  have h_univ_countable : (Set.univ : Set ℝ).Countable := by
    rw [← h_partition]
    exact h_rat_countable.union h_irr_countable
  -- Milestone 4: Contradict the uncountability of the real numbers.
  exact Cardinal.not_countable_real h_univ_countable

/--
Establishes that there exists an explicit bijection between `ℝ` and the subtype of
irrational numbers `{ x : ℝ // Irrational x }`, constructed by mapping an enumeration
of `ℚ` to the even-indexed terms of `irratSeq`, shifting `irratSeq` to its odd-indexed
terms, and fixing all remaining irrational numbers.
-/
theorem irrationals_equiv_real :
    Nonempty (ℝ ≃ { x : ℝ // Irrational x }) := by
  classical
  -- Milestone 1: Enumerate ℚ via a bijection `qEquiv : ℚ ≃ ℕ`.
  let qEquiv : ℚ ≃ ℕ := Denumerable.eqv ℚ
  let s : ℕ → ℝ := irratSeq
  have hs_inj : Function.Injective s := irratSeq_injective
  have hs_irr : ∀ n : ℕ, Irrational (s n) := irratSeq_irrational
  -- Milestone 2: Define the piecewise map `h : ℝ → { x : ℝ // Irrational x }`.
  let h : ℝ → { x : ℝ // Irrational x } := fun x =>
    if hq : x ∈ Set.range ((↑) : ℚ → ℝ) then
      ⟨s (2 * qEquiv hq.choose), hs_irr _⟩
    else if hs : x ∈ Set.range s then
      ⟨s (2 * hs.choose + 1), hs_irr _⟩
    else
      ⟨x, hq⟩
  -- Milestone 3: Establish injectivity of `h` by case analysis on the three partition pieces.
  have h_inj : Function.Injective h := by
    intro x y hxy
    have hval : (h x).val = (h y).val := congrArg Subtype.val hxy
    dsimp only [h] at hval
    by_cases hxq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · rw [dite_eq_left hxq] at hval
      by_cases hyq : y ∈ Set.range ((↑) : ℚ → ℝ)
      · -- Both in ℚ
        rw [dite_eq_left hyq] at hval
        have h_idx : 2 * qEquiv hxq.choose = 2 * qEquiv hyq.choose := hs_inj hval
        have h_qidx : qEquiv hxq.choose = qEquiv hyq.choose := by omega
        have h_q : hxq.choose = hyq.choose := qEquiv.injective h_qidx
        calc
          x = (hxq.choose : ℝ) := hxq.choose_spec.symm
          _ = (hyq.choose : ℝ) := by rw [h_q]
          _ = y := hyq.choose_spec
      · rw [dite_eq_right hyq] at hval
        by_cases hys : y ∈ Set.range s
        · -- x in ℚ, y in range s
          rw [dite_eq_left hys] at hval
          have h_idx : 2 * qEquiv hxq.choose = 2 * hys.choose + 1 := hs_inj hval
          omega
        · -- x in ℚ, y in (ℝ \ ℚ) \ range s
          rw [dite_eq_right hys] at hval
          exfalso
          exact hys ⟨2 * qEquiv hxq.choose, hval⟩
    · rw [dite_eq_right hxq] at hval
      by_cases hxs : x ∈ Set.range s
      · rw [dite_eq_left hxs] at hval
        by_cases hyq : y ∈ Set.range ((↑) : ℚ → ℝ)
        · -- x in range s, y in ℚ
          rw [dite_eq_left hyq] at hval
          have h_idx : 2 * hxs.choose + 1 = 2 * qEquiv hyq.choose := hs_inj hval
          omega
        · rw [dite_eq_right hyq] at hval
          by_cases hys : y ∈ Set.range s
          · -- Both in range s
            rw [dite_eq_left hys] at hval
            have h_idx : 2 * hxs.choose + 1 = 2 * hys.choose + 1 := hs_inj hval
            have h_nat : hxs.choose = hys.choose := by omega
            calc
              x = s hxs.choose := hxs.choose_spec.symm
              _ = s hys.choose := by rw [h_nat]
              _ = y := hys.choose_spec
          · -- x in range s, y in (ℝ \ ℚ) \ range s
            rw [dite_eq_right hys] at hval
            exfalso
            exact hys ⟨2 * hxs.choose + 1, hval⟩
      · rw [dite_eq_right hxs] at hval
        by_cases hyq : y ∈ Set.range ((↑) : ℚ → ℝ)
        · -- x in (ℝ \ ℚ) \ range s, y in ℚ
          rw [dite_eq_left hyq] at hval
          exfalso
          exact hxs ⟨2 * qEquiv hyq.choose, hval.symm⟩
        · rw [dite_eq_right hyq] at hval
          by_cases hys : y ∈ Set.range s
          · -- x in (ℝ \ ℚ) \ range s, y in range s
            rw [dite_eq_left hys] at hval
            exfalso
            exact hxs ⟨2 * hys.choose + 1, hval.symm⟩
          · -- Both in (ℝ \ ℚ) \ range s
            rw [dite_eq_right hys] at hval
            exact hval
  -- Milestone 4: Establish surjectivity of `h` onto the three partition pieces of `ℝ \ ℚ`.
  have h_surj : Function.Surjective h := by
    rintro ⟨y, hy_irr⟩
    by_cases hs : y ∈ Set.range s
    · obtain ⟨k, rfl⟩ := hs
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even index `k = m + m = 2 * m`: preimage is `qEquiv.symm m ∈ ℚ`.
        have hm' : k = 2 * m := by omega
        let q : ℚ := qEquiv.symm m
        refine ⟨(q : ℝ), ?_⟩
        apply Subtype.ext
        dsimp only [h]
        have hq_mem : (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
        rw [dite_eq_left hq_mem]
        have h_choose_eq : hq_mem.choose = q := Rat.cast_injective hq_mem.choose_spec
        rw [h_choose_eq, show qEquiv q = m from qEquiv.apply_symm_apply m, hm']
      · -- Odd index `k = 2 * m + 1`: preimage is `s m ∈ range s`.
        refine ⟨s m, ?_⟩
        apply Subtype.ext
        dsimp only [h]
        have hq_not_mem : s m ∉ Set.range ((↑) : ℚ → ℝ) := hs_irr m
        have hs_mem : s m ∈ Set.range s := ⟨m, rfl⟩
        rw [dite_eq_right hq_not_mem, dite_eq_left hs_mem]
        have h_choose_eq : hs_mem.choose = m := hs_inj hs_mem.choose_spec
        rw [h_choose_eq, hm]
    · -- Remaining irrational `y ∉ range s`: `y` is fixed by `h`.
      refine ⟨y, ?_⟩
      apply Subtype.ext
      dsimp only [h]
      rw [dite_eq_right hy_irr, dite_eq_right hs]
  exact ⟨Equiv.ofBijective h ⟨h_inj, h_surj⟩⟩

/--
Establishes that the set of irrational numbers has the cardinality of the continuum `𝔠`.
-/
theorem card_irrationals_eq_continuum :
    Cardinal.mk { x : ℝ // Irrational x } = Cardinal.continuum := by
  obtain ⟨e⟩ := irrationals_equiv_real
  calc
    Cardinal.mk { x : ℝ // Irrational x } = Cardinal.mk ℝ := Cardinal.mk_congr e.symm
    _ = Cardinal.continuum := Cardinal.mk_real

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the partition of `ℝ` into `ℚ`, the range of `irratSeq`, and the
remaining irrationals is non-trivial: `ℚ` is non-empty, the set of irrationals is
non-empty and contains distinct terms from `irratSeq`, and the sets are disjoint.
-/
lemma irrationals_partition_witness :
    (Set.range ((↑) : ℚ → ℝ)).Nonempty ∧
    ((Set.range ((↑) : ℚ → ℝ))ᶜ).Nonempty ∧
    Disjoint (Set.range ((↑) : ℚ → ℝ)) (Set.range irratSeq) ∧
    (∃ x y : ℝ, Irrational x ∧ Irrational y ∧ x ≠ y) ∧
    Set.range ((↑) : ℚ → ℝ) ∪ Set.range irratSeq ∪
      ((Set.range ((↑) : ℚ → ℝ))ᶜ \ Set.range irratSeq) = Set.univ := by
  refine ⟨⟨0, ⟨0, by norm_num⟩⟩, ?_, irratSeq_disjoint_rat, ?_, real_partition_union⟩
  · exact ⟨Real.sqrt 2, QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sqrt_two_irrational⟩
  · refine ⟨irratSeq 0, irratSeq 1, irratSeq_irrational 0, irratSeq_irrational 1, ?_⟩
    intro h_eq
    have h01 : (0 : ℕ) = 1 := irratSeq_injective h_eq
    omega

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.irrationals_uncountable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms irrationals_uncountable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.irrationals_equiv_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms irrationals_equiv_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.card_irrationals_eq_continuum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_irrationals_eq_continuum

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.irrationals_partition_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms irrationals_partition_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
