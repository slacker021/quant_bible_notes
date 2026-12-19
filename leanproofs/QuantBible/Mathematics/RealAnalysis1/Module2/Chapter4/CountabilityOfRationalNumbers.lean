-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 4 - Countable and Uncountable Sets
# Target: Proposition: Countability of the Rational Numbers
# Markdown Proof: [[Proof of the Countability of the Rational Numbers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: The rational numbers are modeled both as the canonical subset
  `Set.range ((↑) : ℚ → ℝ)` of the real line and as the canonical type `ℚ`. Positive
  denominators are indexed by `ℕ+`, matching the 1-indexed set `{1, 2, 3, ...}` in the
  Markdown proof. Because `Chapter4.UnionOfCountableSets` is not yet formalized, the
  countable union step uses `Set.countable_iUnion` from Mathlib.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas

private def intEnumAux (n : ℕ) : ℤ :=
  if n = 1 then 0
  else if n % 2 = 0 then (n / 2 : ℕ)
  else -((n / 2 : ℕ) : ℤ)

/--
Enumerates the integers without repetition via `h(1) = 0`, `h(2k) = k`, and
`h(2k + 1) = -k` for each positive integer `k`.
-/
private def intEnum (n : ℕ+) : ℤ :=
  intEnumAux n.val

/--
Verifies that `intEnum` is injective on `ℕ+`.
-/
private lemma int_enum_injective : Function.Injective intEnum := by
  intro a b h
  apply PNat.eq
  have ha : 1 ≤ a.val := a.pos
  have hb : 1 ≤ b.val := b.pos
  unfold intEnum intEnumAux at h
  split_ifs at h <;> omega

/--
Verifies that `intEnum` is surjective onto `ℤ`.
-/
private lemma int_enum_surjective : Function.Surjective intEnum := by
  intro z
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · let k : ℕ := (-z).toNat
    have hk_pos : 1 ≤ k := by omega
    refine ⟨⟨2 * k + 1, by omega⟩, ?_⟩
    change intEnumAux (2 * k + 1) = z
    unfold intEnumAux
    have h1 : 2 * k + 1 ≠ 1 := by omega
    have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    omega
  · refine ⟨1, ?_⟩
    change intEnumAux 1 = 0
    unfold intEnumAux
    simp
  · let k : ℕ := z.toNat
    have hk_pos : 1 ≤ k := by omega
    refine ⟨⟨2 * k, by omega⟩, ?_⟩
    change intEnumAux (2 * k) = z
    unfold intEnumAux
    have h1 : 2 * k ≠ 1 := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
    have hdiv : (2 * k) / 2 = k := by omega
    rw [hdiv]
    omega

/--
Establishes that `intEnum` is a bijection from `ℕ+` onto `ℤ`.
-/
private lemma int_enum_bijective : Function.Bijective intEnum :=
  ⟨int_enum_injective, int_enum_surjective⟩

/--
Defines the set `A_q := { p / q | p ∈ ℤ }` of real numbers expressible with fixed
positive denominator `q ∈ ℕ+`.
-/
private noncomputable def rationalFiber (q : ℕ+) : Set ℝ :=
  Set.range (fun p : ℤ => (p : ℝ) / (q : ℝ))

/--
Defines the canonical map `f_q : ℤ → A_q` sending `p` to `p / q`.
-/
private noncomputable def rationalFiberMap (q : ℕ+) (p : ℤ) : rationalFiber q :=
  ⟨(p : ℝ) / (q : ℝ), ⟨p, rfl⟩⟩

/--
Establishes that `f_q : ℤ → A_q` is a bijection for every fixed `q ∈ ℕ+`.
-/
private lemma rational_fiber_map_bijective (q : ℕ+) :
    Function.Bijective (rationalFiberMap q) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast q.pos
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  constructor
  · intro p₁ p₂ h
    have hval : (p₁ : ℝ) / (q : ℝ) = (p₂ : ℝ) / (q : ℝ) := congrArg Subtype.val h
    have hmul : (p₁ : ℝ) = (p₂ : ℝ) := by
      have := congrArg (fun x : ℝ => x * (q : ℝ)) hval
      simpa [div_mul_cancel₀ _ hq_ne] using this
    exact_mod_cast hmul
  · rintro ⟨x, ⟨p, rfl⟩⟩
    exact ⟨p, rfl⟩

/--
Proves that each fiber `A_q` is countable via the explicit bijection `f_q ∘ h : ℕ+ → A_q`.
-/
private lemma rational_fiber_countable (q : ℕ+) : (rationalFiber q).Countable := by
  have h_bij : Function.Bijective (rationalFiberMap q ∘ intEnum) :=
    (rational_fiber_map_bijective q).comp int_enum_bijective
  have h_surj : Function.Surjective (rationalFiberMap q ∘ intEnum) := h_bij.2
  have h_nat_surj :
      Function.Surjective
        (fun n : ℕ => (rationalFiberMap q ∘ intEnum) ⟨n + 1, Nat.succ_pos n⟩) := by
    intro y
    obtain ⟨m, hm⟩ := h_surj y
    refine ⟨m.val - 1, ?_⟩
    have h_eq : (⟨m.val - 1 + 1, Nat.succ_pos (m.val - 1)⟩ : ℕ+) = m := by
      apply PNat.eq
      change m.val - 1 + 1 = m.val
      have : 1 ≤ m.val := m.pos
      omega
    simpa [h_eq] using hm
  exact Set.countable_coe_iff.mp h_nat_surj.countable

/--
Expresses the rational numbers inside `ℝ` as the countable union `⋃ q : ℕ+, A_q`.
-/
private lemma rationals_eq_iUnion_fibers :
    Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℕ+, rationalFiber q := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨r.den, r.den_pos⟩, ?_⟩
    refine ⟨r.num, ?_⟩
    have h_cast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    simpa using h_cast.symm
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨q, p, rfl⟩
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    simp [Rat.cast_div]

-- Zone 5: Primary Target Theorems

/--
Establishes that the set of rational numbers, viewed as a subset of `ℝ`, is countable.
-/
theorem rationals_countable_in_real :
    (Set.range ((↑) : ℚ → ℝ)).Countable := by
  -- Milestone 1: Each fixed-denominator fiber A_q is countable via f_q ∘ h.
  have h_fibers : ∀ q : ℕ+, (rationalFiber q).Countable :=
    rational_fiber_countable
  -- Milestone 2: Express ℚ ⊆ ℝ as the countable union ⋃ q : ℕ+, A_q.
  have h_union : Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℕ+, rationalFiber q :=
    rationals_eq_iUnion_fibers
  -- Milestone 3: Apply the countability of a countable union of countable sets.
  rw [h_union]
  exact Set.countable_iUnion h_fibers

/--
Establishes that the canonical type `ℚ` of rational numbers is countable.
-/
theorem rationals_countable :
    Countable ℚ := by
  -- Milestone 1: The image of ℚ in ℝ is countable.
  have h_range : (Set.range ((↑) : ℚ → ℝ)).Countable :=
    rationals_countable_in_real
  -- Milestone 2: Pull back countability along the injective embedding ℚ ↪ ℝ.
  have h_inj :
      Function.Injective
        (fun r : ℚ => (⟨(r : ℝ), ⟨r, rfl⟩⟩ : Set.range ((↑) : ℚ → ℝ))) := by
    intro r₁ r₂ h
    exact Rat.cast_injective (congrArg Subtype.val h)
  have : Countable (Set.range ((↑) : ℚ → ℝ)) := h_range.to_subtype
  exact Function.Injective.countable h_inj

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
-- Both target theorems have no custom `Prop` premises (they quantify only over the
-- canonical types `ℚ` and `ℝ`). The following witness certifies that the fibers are
-- non-empty, overlap non-trivially (e.g., `1 / 2 = 2 / 4`), and contain distinct rationals.

/--
Certifies that the denominator fibers are non-empty, non-disjoint (sharing `1 / 2` in
`A_2` and `A_4`), and cover distinct rational numbers in `ℝ`.
-/
lemma rationals_countability_witness :
    (Set.range ((↑) : ℚ → ℝ)).Nonempty ∧
    ((1 : ℝ) / 2 ∈ rationalFiber 2 ∩ rationalFiber 4) ∧
    (∃ r₁ r₂ : ℚ, (r₁ : ℝ) ≠ (r₂ : ℝ)) := by
  refine ⟨⟨0, ⟨0, by simp⟩⟩, ?_, ?_⟩
  · constructor
    · refine ⟨1, ?_⟩
      change ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2
      norm_num
    · refine ⟨2, ?_⟩
      change ((2 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = (1 : ℝ) / 2
      norm_num
  · exact ⟨0, 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.rationals_countable_in_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rationals_countable_in_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.rationals_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rationals_countable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.rationals_countability_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rationals_countability_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
