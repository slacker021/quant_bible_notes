-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Volume: Real Analysis 1
# Chapter: Module 2 - The Space of Real Numbers, Chapter 4
# Target: Theorem: Existence and Continuum Cardinality of Transcendental Numbers
# Markdown Proof: [[Proof of the Existence of Transcendental Numbers]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter II, Section 2.4 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every statement mirrors the Markdown proof 1-to-1 using Mathlib's
  canonical predicates `IsAlgebraic ℤ` and `Transcendental ℤ` on `ℝ`, together with
  `Cardinal.continuum` and `Set.Countable`. The Markdown enumeration indexes `ℕ` starting at `1`
  (`a_n ↦ t_{2n-1}`, `t_n ↦ t_{2n}`); in Lean's zero-indexed `ℕ`, this is equivalently
  `a_n ↦ t_{2n+1}` and `t_n ↦ t_{2n}`, partitioning `{t_k | k ∈ ℕ}` into odd and even indices.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

open Cardinal Polynomial

-- Zone 3: Canonical Set Abbreviations
-- No bespoke definitions or typeclass instances are introduced.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that shifting a real algebraic number by an integer yields a real algebraic number,
via the polynomial composition `Q(x) = P(x - n)`.
-/
private lemma isAlgebraic_int_of_add_nat {t : ℝ} {n : ℕ}
    (h_alg : IsAlgebraic ℤ (t + (n : ℝ))) :
    IsAlgebraic ℤ t := by
  obtain ⟨p, hp_ne, hp_eval⟩ := h_alg
  let shift : ℤ[X] := X + C (n : ℤ)
  let q : ℤ[X] := p.comp shift
  have hq_ne : q ≠ 0 := by
    intro hq_zero
    have h_p_eq : p = 0 := by
      have h_comp_inv : q.comp (X - C (n : ℤ)) = p := by
        change (p.comp shift).comp (X - C (n : ℤ)) = p
        rw [comp_assoc]
        have h_id : shift.comp (X - C (n : ℤ)) = X := by
          simp [shift]
        rw [h_id, comp_X]
      rw [hq_zero, zero_comp] at h_comp_inv
      exact h_comp_inv.symm
    exact hp_ne h_p_eq
  refine ⟨q, hq_ne, ?_⟩
  rw [aeval_comp]
  have h_eval_shift : aeval t shift = t + (n : ℝ) := by
    simp [shift]
  rw [h_eval_shift]
  exact hp_eval

/--
Shows that adding any natural number to a real transcendental number preserves transcendence.
-/
private lemma transcendental_add_nat {t₀ : ℝ} (ht₀ : Transcendental ℤ t₀) (n : ℕ) :
    Transcendental ℤ (t₀ + (n : ℝ)) := by
  intro h_alg
  exact ht₀ (isAlgebraic_int_of_add_nat h_alg)

/--
Shows that the sequence `n ↦ t₀ + n` on `ℕ` is injective.
-/
private lemma add_nat_injective (t₀ : ℝ) :
    Function.Injective (fun n : ℕ => t₀ + (n : ℝ)) := by
  intro m n h_eq
  have h_cast : (m : ℝ) = (n : ℝ) := by linarith
  exact_mod_cast h_cast

/--
Shows that the set of real algebraic numbers over `ℤ` is countable.
-/
private lemma countable_real_algebraic :
    ({x : ℝ | IsAlgebraic ℤ x} : Set ℝ).Countable := by
  have h_poly_card : Cardinal.mk ℤ[X] ≤ ℵ₀ := by
    calc
      Cardinal.mk ℤ[X] ≤ max (Cardinal.mk ℤ) ℵ₀ := Polynomial.cardinalMk_le_max
      _ = ℵ₀ := by simp
  have : Countable ℤ[X] := Cardinal.mk_le_aleph0_iff.mp h_poly_card
  have h_sub :
      ({x : ℝ | IsAlgebraic ℤ x} : Set ℝ) ⊆
        ⋃ p : {p : ℤ[X] // p ≠ 0}, {x : ℝ | x ∈ p.val.aroots ℝ} := by
    intro x hx
    obtain ⟨p, hp_ne, hp_eval⟩ := hx
    refine Set.mem_iUnion.mpr ⟨⟨p, hp_ne⟩, ?_⟩
    rw [Set.mem_ofPred_eq, Polynomial.mem_aroots]
    exact ⟨hp_ne, hp_eval⟩
  refine Set.Countable.mono h_sub ?_
  refine Set.countable_iUnion ?_
  intro p
  exact (p.val.aroots ℝ).finite_toSet.countable

/--
Shows that the set of real algebraic numbers over `ℤ` is countably infinite, since it
contains every rational number.
-/
private lemma infinite_real_algebraic :
    Infinite ({x : ℝ | IsAlgebraic ℤ x} : Set ℝ) := by
  have h_inj : Function.Injective (fun n : ℕ =>
      (⟨(n : ℝ), isAlgebraic_natCast (R := ℤ) n⟩ : {x : ℝ | IsAlgebraic ℤ x})) := by
    intro m n h_eq
    have h_val : (m : ℝ) = (n : ℝ) := congrArg Subtype.val h_eq
    exact_mod_cast h_val
  exact Infinite.of_injective _ h_inj

/--
Constructs the piecewise bijection `h : ℝ → {x : ℝ | Transcendental ℤ x}` from a fixed
transcendental number `t₀` and an enumeration `e : ℕ ≃ {x : ℝ | IsAlgebraic ℤ x}`, mapping
`a_n ↦ t₀ + (2n + 1)`, `t₀ + n ↦ t₀ + 2n`, and fixing all elements of `𝕋 \ S`.
-/
private noncomputable def transcendentalBijection
    (t₀ : ℝ) (ht₀ : Transcendental ℤ t₀)
    (e : ℕ ≃ {x : ℝ | IsAlgebraic ℤ x}) :
    ℝ → {x : ℝ | Transcendental ℤ x} :=
  fun x =>
    by
      classical
      exact
        if h_alg : IsAlgebraic ℤ x then
          ⟨t₀ + ((2 * e.symm ⟨x, h_alg⟩ + 1 : ℕ) : ℝ),
            transcendental_add_nat ht₀ (2 * e.symm ⟨x, h_alg⟩ + 1)⟩
        else if h_mem : ∃ n : ℕ, x = t₀ + (n : ℝ) then
          ⟨t₀ + ((2 * Classical.choose h_mem : ℕ) : ℝ),
            transcendental_add_nat ht₀ (2 * Classical.choose h_mem)⟩
        else
          ⟨x, h_alg⟩

/--
Verifies that `transcendentalBijection` is injective by case analysis over the partition
`ℝ = 𝔸 ∪ S ∪ (𝕋 \ S)` and parity of natural numbers.
-/
private lemma transcendentalBijection_injective
    (t₀ : ℝ) (ht₀ : Transcendental ℤ t₀)
    (e : ℕ ≃ {x : ℝ | IsAlgebraic ℤ x}) :
    Function.Injective (transcendentalBijection t₀ ht₀ e) := by
  intro x y h_xy
  classical
  have h_val : (transcendentalBijection t₀ ht₀ e x : ℝ) =
      (transcendentalBijection t₀ ht₀ e y : ℝ) := congrArg Subtype.val h_xy
  dsimp [transcendentalBijection] at h_val
  by_cases hx_alg : IsAlgebraic ℤ x <;> by_cases hy_alg : IsAlgebraic ℤ y
  · simp only [hx_alg, hy_alg, ↓reduceDIte] at h_val
    have h_idx : 2 * e.symm ⟨x, hx_alg⟩ + 1 = 2 * e.symm ⟨y, hy_alg⟩ + 1 :=
      add_nat_injective t₀ h_val
    have h_symm : e.symm ⟨x, hx_alg⟩ = e.symm ⟨y, hy_alg⟩ := by omega
    have h_sub : (⟨x, hx_alg⟩ : {z : ℝ | IsAlgebraic ℤ z}) = ⟨y, hy_alg⟩ :=
      e.symm.injective h_symm
    exact congrArg Subtype.val h_sub
  · by_cases hy_s : ∃ n : ℕ, y = t₀ + (n : ℝ)
    · simp only [hx_alg, hy_alg, hy_s, ↓reduceDIte] at h_val
      have h_idx : 2 * e.symm ⟨x, hx_alg⟩ + 1 = 2 * Classical.choose hy_s :=
        add_nat_injective t₀ h_val
      omega
    · simp only [hx_alg, hy_alg, hy_s, ↓reduceDIte] at h_val
      exact False.elim (hy_s ⟨2 * e.symm ⟨x, hx_alg⟩ + 1, h_val.symm⟩)
  · by_cases hx_s : ∃ n : ℕ, x = t₀ + (n : ℝ)
    · simp only [hx_alg, hy_alg, hx_s, ↓reduceDIte] at h_val
      have h_idx : 2 * Classical.choose hx_s = 2 * e.symm ⟨y, hy_alg⟩ + 1 :=
        add_nat_injective t₀ h_val
      omega
    · simp only [hx_alg, hy_alg, hx_s, ↓reduceDIte] at h_val
      exact False.elim (hx_s ⟨2 * e.symm ⟨y, hy_alg⟩ + 1, h_val⟩)
  · by_cases hx_s : ∃ n : ℕ, x = t₀ + (n : ℝ) <;>
      by_cases hy_s : ∃ n : ℕ, y = t₀ + (n : ℝ)
    · simp only [hx_alg, hy_alg, hx_s, hy_s, ↓reduceDIte] at h_val
      have h_idx : 2 * Classical.choose hx_s = 2 * Classical.choose hy_s :=
        add_nat_injective t₀ h_val
      have h_eq_choose : Classical.choose hx_s = Classical.choose hy_s := by omega
      calc
        x = t₀ + ((Classical.choose hx_s : ℕ) : ℝ) := Classical.choose_spec hx_s
        _ = t₀ + ((Classical.choose hy_s : ℕ) : ℝ) := by rw [h_eq_choose]
        _ = y := (Classical.choose_spec hy_s).symm
    · simp only [hx_alg, hy_alg, hx_s, hy_s, ↓reduceDIte] at h_val
      exact False.elim (hy_s ⟨2 * Classical.choose hx_s, h_val.symm⟩)
    · simp only [hx_alg, hy_alg, hx_s, hy_s, ↓reduceDIte] at h_val
      exact False.elim (hx_s ⟨2 * Classical.choose hy_s, h_val⟩)
    · simp only [hx_alg, hy_alg, hx_s, hy_s, ↓reduceDIte] at h_val
      exact h_val

/--
Verifies that `transcendentalBijection` is surjective by matching every element of `𝕋` to its
unique preimage in `𝔸`, `S`, or `𝕋 \ S`.
-/
private lemma transcendentalBijection_surjective
    (t₀ : ℝ) (ht₀ : Transcendental ℤ t₀)
    (e : ℕ ≃ {x : ℝ | IsAlgebraic ℤ x}) :
    Function.Surjective (transcendentalBijection t₀ ht₀ e) := by
  intro y
  classical
  by_cases hy_s : ∃ k : ℕ, (y : ℝ) = t₀ + (k : ℝ)
  · obtain ⟨k, hk⟩ := hy_s
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨t₀ + (n : ℝ), ?_⟩
      apply Subtype.ext
      dsimp [transcendentalBijection]
      have h_trans : Transcendental ℤ (t₀ + (n : ℝ)) := transcendental_add_nat ht₀ n
      have h_not_alg : ¬ IsAlgebraic ℤ (t₀ + (n : ℝ)) := h_trans
      have h_mem : ∃ m : ℕ, t₀ + (n : ℝ) = t₀ + (m : ℝ) := ⟨n, rfl⟩
      simp only [h_not_alg, h_mem, ↓reduceDIte]
      have h_choose : Classical.choose h_mem = n :=
        (add_nat_injective t₀ (Classical.choose_spec h_mem)).symm
      rw [h_choose, hk]
      push_cast
      ring
    · refine ⟨(e n : ℝ), ?_⟩
      apply Subtype.ext
      dsimp [transcendentalBijection]
      have h_alg : IsAlgebraic ℤ (e n : ℝ) := (e n).property
      simp only [h_alg, ↓reduceDIte]
      have h_symm : e.symm ⟨(e n : ℝ), h_alg⟩ = n := e.symm_apply_apply n
      rw [h_symm, hk]
  · refine ⟨(y : ℝ), ?_⟩
    apply Subtype.ext
    dsimp [transcendentalBijection]
    have h_not_alg : ¬ IsAlgebraic ℤ (y : ℝ) := y.property
    simp only [h_not_alg, hy_s, ↓reduceDIte]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Partitions the real line into the disjoint union of real algebraic numbers and real
transcendental numbers.
-/
theorem real_partition_algebraic_transcendental :
    ({x : ℝ | IsAlgebraic ℤ x} ∪ {x : ℝ | Transcendental ℤ x} = Set.univ) ∧
    ({x : ℝ | IsAlgebraic ℤ x} ∩ {x : ℝ | Transcendental ℤ x} = ∅) := by
  constructor
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em (IsAlgebraic ℤ x)
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ⟨h_alg, h_trans⟩
    exact h_trans h_alg

/--
Establishes that the set of real transcendental numbers is uncountable and hence non-empty,
by contradicting the uncountability of `ℝ` from the partition `ℝ = 𝔸 ∪ 𝕋`.
-/
theorem transcendental_uncountable_and_nonempty :
    ¬ ({x : ℝ | Transcendental ℤ x} : Set ℝ).Countable ∧
    ({x : ℝ | Transcendental ℤ x} : Set ℝ).Nonempty := by
  -- Milestone 1: Deduce uncountability from the partition ℝ = 𝔸 ∪ 𝕋.
  have h_uncountable : ¬ ({x : ℝ | Transcendental ℤ x} : Set ℝ).Countable := by
    intro h_trans_cnt
    have h_alg_cnt : ({x : ℝ | IsAlgebraic ℤ x} : Set ℝ).Countable :=
      countable_real_algebraic
    have h_union_cnt :
        ({x : ℝ | IsAlgebraic ℤ x} ∪ {x : ℝ | Transcendental ℤ x} : Set ℝ).Countable :=
      h_alg_cnt.union h_trans_cnt
    rw [real_partition_algebraic_transcendental.1] at h_union_cnt
    exact Cardinal.not_countable_real h_union_cnt
  -- Milestone 2: Conclude non-emptiness because the empty set is countable.
  have h_nonempty : ({x : ℝ | Transcendental ℤ x} : Set ℝ).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty] at h_uncountable
    exact h_uncountable Set.countable_empty
  exact ⟨h_uncountable, h_nonempty⟩

/--
Proves the existence of a real transcendental number.
-/
theorem exists_transcendental_real :
    ∃ t : ℝ, Transcendental ℤ t :=
  transcendental_uncountable_and_nonempty.2

/--
Constructs an explicit bijection between `ℝ` and the set of real transcendental numbers,
establishing that the real transcendental numbers have the cardinality of the continuum `𝔠`.
-/
theorem transcendental_card_eq_continuum :
    Cardinal.mk {x : ℝ | Transcendental ℤ x} = Cardinal.continuum := by
  -- Milestone 1: Select a base transcendental number t₀ ∈ 𝕋.
  obtain ⟨t₀, ht₀⟩ := exists_transcendental_real
  -- Milestone 2: Enumerate the countably infinite set 𝔸 via a bijection e : ℕ ≃ 𝔸.
  have : Countable {x : ℝ | IsAlgebraic ℤ x} :=
    countable_real_algebraic.to_subtype
  have : Infinite {x : ℝ | IsAlgebraic ℤ x} := infinite_real_algebraic
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {x : ℝ | IsAlgebraic ℤ x})
  -- Milestone 3: Assemble the piecewise bijection h : ℝ ≃ 𝕋.
  have h_bij : Function.Bijective (transcendentalBijection t₀ ht₀ e) :=
    ⟨transcendentalBijection_injective t₀ ht₀ e,
     transcendentalBijection_surjective t₀ ht₀ e⟩
  let h_equiv : ℝ ≃ {x : ℝ | Transcendental ℤ x} :=
    Equiv.ofBijective (transcendentalBijection t₀ ht₀ e) h_bij
  -- Milestone 4: Transfer cardinality from ℝ to 𝕋 and identify #ℝ = 𝔠.
  calc
    Cardinal.mk {x : ℝ | Transcendental ℤ x}
        = Cardinal.mk ℝ := Cardinal.mk_congr h_equiv.symm
    _ = Cardinal.continuum := Cardinal.mk_real

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the set of real transcendental numbers is non-empty and contains at least two
distinct elements (namely `t₀` and `t₀ + 1`), witnessing non-degeneracy of the continuum.
-/
theorem transcendental_nontrivial_witness :
    ({x : ℝ | Transcendental ℤ x} : Set ℝ).Nontrivial := by
  obtain ⟨t₀, ht₀⟩ := exists_transcendental_real
  have ht₁ : Transcendental ℤ (t₀ + 1) := by
    have h_shift := transcendental_add_nat ht₀ 1
    simpa using h_shift
  refine ⟨t₀, ht₀, t₀ + 1, ht₁, ?_⟩
  linarith

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.real_partition_algebraic_transcendental' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_partition_algebraic_transcendental

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.transcendental_uncountable_and_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transcendental_uncountable_and_nonempty

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.exists_transcendental_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transcendental_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.transcendental_card_eq_continuum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transcendental_card_eq_continuum

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.transcendental_nontrivial_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transcendental_nontrivial_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
