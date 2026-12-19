-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.InductionPrinciple

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–7: Algebraic, Order, and Well-Ordering Properties of Natural Numbers
# Markdown Proof: [[Proof of the Properties of Natural Numbers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes additive closure of `RealNat`: for all `m, n ∈ RealNat`, `m + n ∈ RealNat`.
-/
theorem realNat_add_mem
    {m n : ℝ}
    (hm : m ∈ RealNat)
    (hn : n ∈ RealNat) :
    m + n ∈ RealNat := by
  let E : Set ℝ := { k ∈ RealNat | m + k ∈ RealNat }
  have h_sub : E ⊆ RealNat := fun _ hk => hk.1
  -- Milestone 1: Base case `1 ∈ E`.
  have h_base : (1 : ℝ) ∈ E := ⟨one_mem_realNat, add_one_mem_realNat hm⟩
  -- Milestone 2: Inductive step `k ∈ E → k + 1 ∈ E`.
  have h_step : ∀ k ∈ RealNat, k ∈ E → k + 1 ∈ E := by
    intro k hk_nat hk_E
    refine ⟨add_one_mem_realNat hk_nat, ?_⟩
    have h_assoc : m + (k + 1) = (m + k) + 1 := by ring
    rw [h_assoc]
    exact add_one_mem_realNat hk_E.2
  have h_eq : E = RealNat := induction_principle E h_sub h_base h_step
  have hn_E : n ∈ E := by
    rw [h_eq]
    exact hn
  exact hn_E.2

/--
Establishes multiplicative closure of `RealNat`: for all `m, n ∈ RealNat`, `m * n ∈ RealNat`.
-/
theorem realNat_mul_mem
    {m n : ℝ}
    (hm : m ∈ RealNat)
    (hn : n ∈ RealNat) :
    m * n ∈ RealNat := by
  let E : Set ℝ := { k ∈ RealNat | m * k ∈ RealNat }
  have h_sub : E ⊆ RealNat := fun _ hk => hk.1
  -- Milestone 1: Base case `1 ∈ E`.
  have h_base : (1 : ℝ) ∈ E := by
    refine ⟨one_mem_realNat, ?_⟩
    simpa using hm
  -- Milestone 2: Inductive step `k ∈ E → k + 1 ∈ E` via distributivity and additive closure.
  have h_step : ∀ k ∈ RealNat, k ∈ E → k + 1 ∈ E := by
    intro k hk_nat hk_E
    refine ⟨add_one_mem_realNat hk_nat, ?_⟩
    have h_dist : m * (k + 1) = m * k + m := by ring
    rw [h_dist]
    exact realNat_add_mem hk_E.2 hm
  have h_eq : E = RealNat := induction_principle E h_sub h_base h_step
  have hn_E : n ∈ E := by
    rw [h_eq]
    exact hn
  exact hn_E.2

/--
Certifies that the premises of `realNat_add_mem` and `realNat_mul_mem` are jointly
satisfiable by distinct elements of `RealNat`.
-/
lemma realNat_closure_witness :
    ∃ m n : ℝ, m ∈ RealNat ∧ n ∈ RealNat ∧ m ≠ n := by
  have h2 : (2 : ℝ) ∈ RealNat := by
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat
  exact ⟨1, 2, one_mem_realNat, h2, by norm_num⟩

end Proposition1

section Proposition2

/--
Establishes predecessor existence in `RealNat`: every natural number `n ≠ 1`
satisfies `n - 1 ∈ RealNat`.
-/
theorem realNat_sub_one_mem
    {n : ℝ}
    (hn : n ∈ RealNat)
    (h_ne : n ≠ 1) :
    n - 1 ∈ RealNat := by
  let E : Set ℝ := { k ∈ RealNat | k = 1 ∨ k - 1 ∈ RealNat }
  have h_sub : E ⊆ RealNat := fun _ hk => hk.1
  have h_base : (1 : ℝ) ∈ E := ⟨one_mem_realNat, Or.inl rfl⟩
  have h_step : ∀ k ∈ RealNat, k ∈ E → k + 1 ∈ E := by
    intro k hk_nat _
    refine ⟨add_one_mem_realNat hk_nat, Or.inr ?_⟩
    have h_pred : (k + 1) - 1 = k := by ring
    rw [h_pred]
    exact hk_nat
  have h_eq : E = RealNat := induction_principle E h_sub h_base h_step
  have hn_E : n ∈ E := by
    rw [h_eq]
    exact hn
  rcases hn_E.2 with h_eq_one | h_pred
  · exact False.elim (h_ne h_eq_one)
  · exact h_pred

/--
Certifies that the premises of `realNat_sub_one_mem` are satisfiable.
-/
lemma realNat_sub_one_mem_witness :
    ∃ n : ℝ, n ∈ RealNat ∧ n ≠ 1 := by
  have h2 : (2 : ℝ) ∈ RealNat := by
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat
  exact ⟨2, h2, by norm_num⟩

end Proposition2

section Proposition3

/--
Establishes that every element of `RealNat` is at least `1` and satisfies `x = 1 ∨ 2 ≤ x`.
-/
private lemma realNat_eq_one_or_two_le {x : ℝ} (hx : x ∈ RealNat) :
    x = 1 ∨ (2 : ℝ) ≤ x := by
  let M : Set ℝ := { y ∈ RealNat | y = 1 ∨ (2 : ℝ) ≤ y }
  have h_sub : M ⊆ RealNat := fun _ hy => hy.1
  have h_base : (1 : ℝ) ∈ M := ⟨one_mem_realNat, Or.inl rfl⟩
  have h_step : ∀ y ∈ RealNat, y ∈ M → y + 1 ∈ M := by
    intro y hy_nat hy_M
    refine ⟨add_one_mem_realNat hy_nat, Or.inr ?_⟩
    rcases hy_M.2 with rfl | h_ge
    · norm_num
    · linarith
  have h_eq : M = RealNat := induction_principle M h_sub h_base h_step
  have hx_M : x ∈ M := by
    rw [h_eq]
    exact hx
  exact hx_M.2

/--
Establishes that `1` is a lower bound for `RealNat`.
-/
lemma one_le_of_mem_realNat {x : ℝ} (hx : x ∈ RealNat) : (1 : ℝ) ≤ x := by
  rcases realNat_eq_one_or_two_le hx with rfl | h_ge
  · exact le_rfl
  · linarith

/--
Establishes that for every `n ∈ RealNat`, `n + 1` is the least natural number
strictly exceeding `n`.
-/
theorem realNat_least_gt
    {n : ℝ}
    (hn : n ∈ RealNat) :
    IsLeast { x ∈ RealNat | n < x } (n + 1) := by
  let E : Set ℝ := { k ∈ RealNat | IsLeast { x ∈ RealNat | k < x } (k + 1) }
  have h_sub : E ⊆ RealNat := fun _ hk => hk.1
  -- Milestone 1: Base step for `k = 1`.
  have h_base : (1 : ℝ) ∈ E := by
    refine ⟨one_mem_realNat, ?_⟩
    constructor
    · exact ⟨add_one_mem_realNat one_mem_realNat, by norm_num⟩
    · intro x hx
      rcases realNat_eq_one_or_two_le hx.1 with rfl | h_ge
      · exact False.elim (lt_irrefl (1 : ℝ) hx.2)
      · linarith
  -- Milestone 2: Inductive step `k ∈ E → k + 1 ∈ E`.
  have h_step : ∀ k ∈ RealNat, k ∈ E → k + 1 ∈ E := by
    intro k hk_nat hk_E
    refine ⟨add_one_mem_realNat hk_nat, ?_⟩
    constructor
    · exact ⟨add_one_mem_realNat (add_one_mem_realNat hk_nat), by linarith⟩
    · intro x hx
      have hk_ge : (1 : ℝ) ≤ k := one_le_of_mem_realNat hk_nat
      have hx_ne_one : x ≠ 1 := by linarith [hx.2]
      have hy_nat : x - 1 ∈ RealNat := realNat_sub_one_mem hx.1 hx_ne_one
      have hy_gt : k < x - 1 := by linarith [hx.2]
      have hy_ge : k + 1 ≤ x - 1 := hk_E.2.2 ⟨hy_nat, hy_gt⟩
      linarith
  have h_eq : E = RealNat := induction_principle E h_sub h_base h_step
  have hn_E : n ∈ E := by
    rw [h_eq]
    exact hn
  exact hn_E.2

end Proposition3

section Proposition4

/--
Establishes discrete spacing in `RealNat`: if `m, n ∈ RealNat` satisfy `n < m`,
then `n + 1 ≤ m`.
-/
theorem realNat_add_one_le_of_lt
    {m n : ℝ}
    (hm : m ∈ RealNat)
    (hn : n ∈ RealNat)
    (h_lt : n < m) :
    n + 1 ≤ m := by
  have h_least : IsLeast { x ∈ RealNat | n < x } (n + 1) := realNat_least_gt hn
  exact h_least.2 ⟨hm, h_lt⟩

/--
Certifies that the premises of `realNat_add_one_le_of_lt` are jointly satisfiable.
-/
lemma realNat_add_one_le_of_lt_witness :
    ∃ m n : ℝ, m ∈ RealNat ∧ n ∈ RealNat ∧ n < m := by
  have h2 : (2 : ℝ) ∈ RealNat := by
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat
  exact ⟨2, 1, h2, one_mem_realNat, by norm_num⟩

end Proposition4

section Proposition5

/--
Establishes that no natural number lies strictly between `n` and `n + 1`.
-/
theorem realNat_no_between_succ
    {n : ℝ}
    (hn : n ∈ RealNat) :
    ¬ ∃ x ∈ RealNat, n < x ∧ x < n + 1 := by
  rintro ⟨x, hx_nat, h_left, h_right⟩
  have h_le : n + 1 ≤ x := realNat_add_one_le_of_lt hx_nat hn h_left
  linarith

end Proposition5

section Proposition6

/--
Establishes that for `n ∈ RealNat` with `n ≠ 1`, no natural number lies
strictly between `n - 1` and `n`.
-/
theorem realNat_no_between_pred
    {n : ℝ}
    (hn : n ∈ RealNat)
    (h_ne : n ≠ 1) :
    ¬ ∃ x ∈ RealNat, n - 1 < x ∧ x < n := by
  have hm_nat : n - 1 ∈ RealNat := realNat_sub_one_mem hn h_ne
  rintro ⟨x, hx_nat, h_left, h_right⟩
  have h_right' : x < (n - 1) + 1 := by linarith
  exact realNat_no_between_succ hm_nat ⟨x, hx_nat, h_left, h_right'⟩

end Proposition6

section Proposition7

/--
Establishes the Well-Ordering Principle for `RealNat`: every non-empty subset
`S ⊆ RealNat` possesses a unique minimal element.
-/
theorem realNat_well_ordering
    (S : Set ℝ)
    (h_sub : S ⊆ RealNat)
    (h_ne : S.Nonempty) :
    ∃! m : ℝ, IsLeast S m := by
  classical
  -- Uniqueness follows from antisymmetry once existence is established.
  suffices h_exists : ∃ m : ℝ, IsLeast S m by
    rcases h_exists with ⟨m, hm⟩
    refine ⟨m, hm, ?_⟩
    intro m' hm'
    exact le_antisymm (hm'.2 hm.1) (hm.2 hm'.1)
  -- Case 1: `1 ∈ S`.
  by_cases h1 : (1 : ℝ) ∈ S
  · refine ⟨1, h1, ?_⟩
    intro s hs
    exact one_le_of_mem_realNat (h_sub hs)
  -- Case 2: `1 ∉ S`; form the set `B` of strict natural lower bounds of `S`.
  · let B : Set ℝ := { k ∈ RealNat | ∀ s ∈ S, k < s }
    have h_B_sub : B ⊆ RealNat := fun _ hk => hk.1
    have h1_mem_B : (1 : ℝ) ∈ B := by
      refine ⟨one_mem_realNat, ?_⟩
      intro s hs
      have h_le : (1 : ℝ) ≤ s := one_le_of_mem_realNat (h_sub hs)
      have h_ne_s : (1 : ℝ) ≠ s := fun h_eq => h1 (h_eq ▸ hs)
      exact lt_of_le_of_ne h_le h_ne_s
    -- Milestone 1: `B` cannot be closed under succession; otherwise `B = RealNat`.
    have h_not_step : ¬ (∀ k ∈ RealNat, k ∈ B → k + 1 ∈ B) := by
      intro h_step
      have h_B_eq : B = RealNat := induction_principle B h_B_sub h1_mem_B h_step
      rcases h_ne with ⟨s₀, hs₀⟩
      have hs₀_B : s₀ ∈ B := by
        rw [h_B_eq]
        exact h_sub hs₀
      exact lt_irrefl s₀ (hs₀_B.2 s₀ hs₀)
    -- Milestone 2: Extract `k₀ ∈ B` with `k₀ + 1 ∉ B` and verify `k₀ + 1 = min S`.
    push Not at h_not_step
    rcases h_not_step with ⟨k₀, hk₀_nat, hk₀_B, hk₀_succ_not_B⟩
    have h_lb : ∀ s ∈ S, k₀ + 1 ≤ s := by
      intro s hs
      exact realNat_add_one_le_of_lt (h_sub hs) hk₀_nat (hk₀_B.2 s hs)
    have h_mem_S : k₀ + 1 ∈ S := by
      have h_not_all : ¬ (∀ s ∈ S, k₀ + 1 < s) := by
        intro h_all
        exact hk₀_succ_not_B ⟨add_one_mem_realNat hk₀_nat, h_all⟩
      push Not at h_not_all
      rcases h_not_all with ⟨s₀, hs₀, h_le_s₀⟩
      have h_eq : k₀ + 1 = s₀ := le_antisymm (h_lb s₀ hs₀) h_le_s₀
      rw [h_eq]
      exact hs₀
    exact ⟨k₀ + 1, h_mem_S, h_lb⟩

/--
Certifies that the premises of `realNat_well_ordering` are jointly satisfiable
by a non-trivial subset of `RealNat`.
-/
lemma realNat_well_ordering_witness :
    ∃ S : Set ℝ, S ⊆ RealNat ∧ S.Nonempty ∧ S.Nontrivial := by
  refine ⟨RealNat, Set.Subset.rfl, ⟨1, one_mem_realNat⟩, ?_⟩
  have h2 : (2 : ℝ) ∈ RealNat := by
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat
  exact ⟨1, one_mem_realNat, 2, h2, by norm_num⟩

end Proposition7

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_add_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_add_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_mul_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_closure_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_closure_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_sub_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_sub_one_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_sub_one_mem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_sub_one_mem_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.one_le_of_mem_realNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_of_mem_realNat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_least_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_least_gt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_add_one_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_add_one_le_of_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_add_one_le_of_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_add_one_le_of_lt_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_no_between_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_no_between_succ

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_no_between_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_no_between_pred

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_well_ordering' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_well_ordering

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realNat_well_ordering_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realNat_well_ordering_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
