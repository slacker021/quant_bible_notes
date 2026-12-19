import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 4 - Countable and Uncountable Sets
# Target: Proposition: Subsets of Countable Sets
# Markdown Proof: [[Proof of the Subsets of Countable Sets]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.4 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  In the source proof, "countable" denotes countably infinite (`Nonempty (ℕ ≃ X)`),
  and "at most countable" denotes finite or countably infinite
  (`A.Finite ∨ Nonempty (ℕ ≃ A)`). A corollary bridges directly to Mathlib's
  canonical `Set.Countable` predicate.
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
Constructs a strictly increasing sequence of indices in a subset `I ⊆ ℕ`
whenever `I` is non-empty and unbounded above, selecting the minimal remaining
index at each step by well-ordering.
-/
private lemma unbounded_nat_subset_equiv
    (I : Set ℕ)
    (h_ne : I.Nonempty)
    (h_unbdd : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ n ∈ I) :
    Nonempty (ℕ ≃ I) := by
  classical
  -- Milestone 1: Define the strictly increasing minimal-index sequence `seq`.
  let minI : ℕ := Nat.find h_ne
  have h_minI_mem : minI ∈ I := Nat.find_spec h_ne
  have h_minI_min : ∀ m : ℕ, m < minI → m ∉ I := by
    intro m hm
    exact Nat.find_min h_ne hm
  let nextI (prev : ℕ) : ℕ := Nat.find (h_unbdd prev)
  have h_nextI_spec : ∀ prev : ℕ, prev < nextI prev ∧ nextI prev ∈ I := by
    intro prev
    exact Nat.find_spec (h_unbdd prev)
  have h_nextI_min : ∀ prev m : ℕ, prev < m → m < nextI prev → m ∉ I := by
    intro prev m h_low h_high hm
    exact Nat.find_min (h_unbdd prev) h_high ⟨h_low, hm⟩
  let seq : ℕ → ℕ :=
    Nat.rec minI (fun _ prev => nextI prev)
  have h_mem : ∀ k : ℕ, seq k ∈ I := by
    intro k
    cases k with
    | zero => exact h_minI_mem
    | succ k => exact (h_nextI_spec (seq k)).2
  have h_step : ∀ k : ℕ, seq k < seq (k + 1) := by
    intro k
    exact (h_nextI_spec (seq k)).1
  have h_strict : StrictMono seq := strictMono_nat_of_lt_succ h_step
  -- Milestone 2: Verify `k ≤ seq k` by induction on `k`.
  have h_ge : ∀ k : ℕ, k ≤ seq k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h_lt : seq k < seq (k + 1) := h_step k
      omega
  -- Milestone 3: Record the minimality exclusion properties between consecutive indices.
  have h_min_zero : ∀ m : ℕ, m < seq 0 → m ∉ I := h_minI_min
  have h_min_succ : ∀ k m : ℕ, seq k < m → m < seq (k + 1) → m ∉ I :=
    fun k m h_low h_high => h_nextI_min (seq k) m h_low h_high
  -- Milestone 4: Assemble the mapping `g : ℕ → I` and verify bijectivity.
  let g : ℕ → I := fun k => ⟨seq k, h_mem k⟩
  have h_inj : Function.Injective g := by
    intro i j hij
    have h_val : seq i = seq j := congrArg Subtype.val hij
    exact h_strict.injective h_val
  have h_surj : Function.Surjective g := by
    intro ⟨m, hm⟩
    have h_exists_ge : ∃ k : ℕ, m ≤ seq k := ⟨m, h_ge m⟩
    let k : ℕ := @Nat.find (fun k => m ≤ seq k) (fun k => Nat.decLe m (seq k)) h_exists_ge
    have h_le : m ≤ seq k := @Nat.find_spec (fun k => m ≤ seq k) (fun k => Nat.decLe m (seq k)) h_exists_ge
    have h_eq : seq k = m := by
      rcases eq_or_lt_of_le h_le with h_eq_m | h_lt_m
      · exact h_eq_m.symm
      · cases hk : k with
        | zero =>
          rw [hk] at h_lt_m
          exact absurd hm (h_min_zero m h_lt_m)
        | succ j =>
          rw [hk] at h_lt_m
          have h_not_le : ¬ (m ≤ seq j) := by
            apply @Nat.find_min (fun k => m ≤ seq k) (fun k => Nat.decLe m (seq k)) h_exists_ge
            change j < k
            rw [hk]
            exact Nat.lt_succ_self j
          have h_low : seq j < m := Nat.lt_of_not_ge h_not_le
          exact absurd hm (h_min_succ j m h_low h_lt_m)
    exact ⟨k, Subtype.ext h_eq⟩
  exact ⟨Equiv.ofBijective g ⟨h_inj, h_surj⟩⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that every subset `A` of a countably infinite set `X` is either
finite or countably infinite (that is, at most countable).
-/
theorem subsets_of_countable_sets
    {α : Type*}
    (X A : Set α)
    (h_countable : Nonempty (ℕ ≃ X))
    (h_sub : A ⊆ X) :
    A.Finite ∨ Nonempty (ℕ ≃ A) := by
  classical
  -- Milestone 1: Handle the empty subset directly.
  by_cases h_ne : A.Nonempty
  · -- Milestone 2: Pull `A` back along a bijection `f : ℕ ≃ X` to an index set `I ⊆ ℕ`.
    obtain ⟨f⟩ := h_countable
    let I : Set ℕ := { n : ℕ | (f n : α) ∈ A }
    have hI_ne : I.Nonempty := by
      obtain ⟨a, ha⟩ := h_ne
      refine ⟨f.symm ⟨a, h_sub ha⟩, ?_⟩
      change (f (f.symm ⟨a, h_sub ha⟩) : α) ∈ A
      rw [Equiv.apply_symm_apply]
      exact ha
    -- Milestone 3: Distinguish between terminating (bounded) and unending (unbounded) selection.
    by_cases h_unbdd : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ n ∈ I
    · -- Case 2: The recursive minimal-index sequence yields a bijection `ℕ ≃ A`.
      right
      obtain ⟨eI⟩ := unbounded_nat_subset_equiv I hI_ne h_unbdd
      let eIA : I ≃ A :=
        { toFun := fun n => ⟨(f n.val : α), n.property⟩
          invFun := fun a =>
            ⟨f.symm ⟨a.val, h_sub a.property⟩, by
              change (f (f.symm ⟨a.val, h_sub a.property⟩) : α) ∈ A
              rw [Equiv.apply_symm_apply]
              exact a.property⟩
          left_inv := by
            intro ⟨n, hn⟩
            apply Subtype.ext
            exact f.symm_apply_apply n
          right_inv := by
            intro ⟨a, ha⟩
            apply Subtype.ext
            change (f (f.symm ⟨a, h_sub ha⟩) : α) = a
            rw [Equiv.apply_symm_apply] }
      exact ⟨eI.trans eIA⟩
    · -- Case 1: The index set `I` is bounded above by some `M`, so `A` is finite.
      left
      push Not at h_unbdd
      obtain ⟨M, hM⟩ := h_unbdd
      have hI_sub_fin : I ⊆ ↑(Finset.range (M + 1)) := by
        intro n hn
        have h_le : n ≤ M := Nat.le_of_not_lt (fun h_lt => hM n h_lt hn)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le h_le)
      have hI_fin : I.Finite := (Finset.finite_toSet _).subset hI_sub_fin
      have hA_sub_img : A ⊆ (fun n : ℕ => (f n : α)) '' I := by
        intro a ha
        refine ⟨f.symm ⟨a, h_sub ha⟩, ?_, ?_⟩
        · change (f (f.symm ⟨a, h_sub ha⟩) : α) ∈ A
          rw [Equiv.apply_symm_apply]
          exact ha
        · change (f (f.symm ⟨a, h_sub ha⟩) : α) = a
          rw [Equiv.apply_symm_apply]
      exact (hI_fin.image (fun n : ℕ => (f n : α))).subset hA_sub_img
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp h_ne]
    exact Set.finite_empty

/--
Corollary bridging `subsets_of_countable_sets` to Mathlib's canonical
`Set.Countable` predicate: every subset of a countable set is countable.
-/
theorem subsets_of_countable_sets_countable
    {α : Type*}
    (X A : Set α)
    (h_countable : X.Countable)
    (h_sub : A ⊆ X) :
    A.Countable := by
  exact h_countable.mono h_sub

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `subsets_of_countable_sets` are jointly
satisfiable by a proper, non-empty, non-trivial subset of a countably infinite
set.
-/
lemma subsets_of_countable_sets_witness :
    ∃ (X A : Set ℕ),
      Nonempty (ℕ ≃ X) ∧
      A ⊆ X ∧
      A.Nonempty ∧
      A.Nontrivial ∧
      A ⊂ X := by
  let X : Set ℕ := Set.univ
  let A : Set ℕ := { n : ℕ | n % 2 = 0 }
  refine ⟨X, A, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨Equiv.Set.univ ℕ |>.symm⟩
  · exact Set.subset_univ A
  · exact ⟨0, by decide⟩
  · refine ⟨0, by decide, 2, by decide, by decide⟩
  · refine ⟨Set.subset_univ A, ?_⟩
    intro h_rev
    have h_one : (1 : ℕ) % 2 = 0 := h_rev (Set.mem_univ 1)
    omega

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.subsets_of_countable_sets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsets_of_countable_sets

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.subsets_of_countable_sets_countable' does not depend on any axioms
-/
#guard_msgs in
#print axioms subsets_of_countable_sets_countable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.subsets_of_countable_sets_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subsets_of_countable_sets_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
