-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 2
# Target: Theorem: Every Spanning List Contains a Basis
# Markdown Proof: [[Proof that Every Spanning List Contains a Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 2.B, Theorem 2.31 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to any `[Field 𝔽]` to state the
  result at the highest valid coordinate-free abstraction. Additional Lean-only
  technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
  A finite sublist preserving relative order is represented by a strictly
  monotone index map `ι : Fin m → Fin n` with reduced list `v ∘ ι`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2

open BigOperators

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that appending a vector outside the span of a linearly independent
finite list preserves linear independence.
-/
private lemma linear_independent_snoc_of_not_mem_span
    {m : ℕ}
    (w : Fin m → V)
    (u : V)
    (h_li : LinearIndependent 𝔽 w)
    (h_not_mem : u ∉ Submodule.span 𝔽 (Set.range w)) :
    LinearIndependent 𝔽 (Fin.snoc w u) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h_split :
      (∑ i : Fin m, a (Fin.castSucc i) • w i) + a (Fin.last m) • u = 0 := by
    simpa [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using ha
  have h_last_zero : a (Fin.last m) = 0 := by
    by_contra h_ne
    have h_u_eq : u = -((a (Fin.last m))⁻¹ • ∑ i : Fin m, a (Fin.castSucc i) • w i) := by
      have h_smul_eq : a (Fin.last m) • u = -(∑ i : Fin m, a (Fin.castSucc i) • w i) :=
        eq_neg_of_add_eq_zero_right h_split
      calc
        u = (a (Fin.last m))⁻¹ • (a (Fin.last m) • u) := by
            rw [inv_smul_smul₀ h_ne]
        _ = (a (Fin.last m))⁻¹ • (-(∑ i : Fin m, a (Fin.castSucc i) • w i)) := by
            rw [h_smul_eq]
        _ = -((a (Fin.last m))⁻¹ • ∑ i : Fin m, a (Fin.castSucc i) • w i) := by
            rw [smul_neg]
    have h_sum_mem : (∑ i : Fin m, a (Fin.castSucc i) • w i) ∈ Submodule.span 𝔽 (Set.range w) := by
      apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ (a (Fin.castSucc i)) (Submodule.subset_span ⟨i, rfl⟩)
    have h_u_mem : u ∈ Submodule.span 𝔽 (Set.range w) := by
      rw [h_u_eq]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ h_sum_mem)
    exact h_not_mem h_u_mem
  have h_prefix_zero : ∑ i : Fin m, a (Fin.castSucc i) • w i = 0 := by
    simpa [h_last_zero] using h_split
  have h_coeff_prefix : ∀ i : Fin m, a (Fin.castSucc i) = 0 :=
    (Fintype.linearIndependent_iff.mp h_li) (fun i => a (Fin.castSucc i)) h_prefix_zero
  intro j
  refine Fin.lastCases ?_ ?_ j
  · exact h_last_zero
  · intro i
    exact h_coeff_prefix i

/--
Carries out the sequential pruning induction over prefixes of length `k ≤ n`,
producing an order-preserving sublist of `v_0, ..., v_{k-1}` that is linearly
independent and shares the same span as the prefix.
-/
private lemma sequential_pruning_invariant
    {n : ℕ}
    (v : Fin n → V)
    (k : ℕ)
    (hk : k ≤ n) :
    ∃ (m : ℕ) (ι : Fin m → Fin n),
      StrictMono ι ∧
      (∀ i : Fin m, (ι i).val < k) ∧
      Submodule.span 𝔽 (Set.range (v ∘ ι)) =
        Submodule.span 𝔽 (Set.range (fun i : Fin k => v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) ∧
      LinearIndependent 𝔽 (v ∘ ι) := by
  classical
  induction k with
  | zero =>
    refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · simp
    · rw [Fintype.linearIndependent_iff]
      intro a _ i
      exact Fin.elim0 i
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hk_le : k ≤ n := Nat.le_of_lt hk_lt
    rcases ih hk_le with ⟨m, ι, h_mono, h_bound, h_span, h_li⟩
    let v_k : V := v ⟨k, hk_lt⟩
    let prefix_k : Fin k → V := fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
    let prefix_succ : Fin (k + 1) → V := fun i => v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    have h_prefix_range : Set.range prefix_succ = insert v_k (Set.range prefix_k) := by
      ext u
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases ?_ ?_ i
        · left
          rfl
        · intro j
          right
          exact ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last k, rfl⟩
        · exact ⟨Fin.castSucc j, rfl⟩
    have h_span_succ :
        Submodule.span 𝔽 (Set.range prefix_succ) =
          Submodule.span 𝔽 (insert v_k (Set.range (v ∘ ι))) := by
      rw [h_prefix_range, Set.insert_eq, Submodule.span_union, Set.insert_eq, Submodule.span_union,
        ← h_span]
    by_cases h_mem : v_k ∈ Submodule.span 𝔽 (Set.range (v ∘ ι))
    · -- Subcase A: delete `v_k` and retain `ι`.
      refine ⟨m, ι, h_mono, ?_, ?_, h_li⟩
      · intro i
        exact Nat.lt_succ_of_lt (h_bound i)
      · apply le_antisymm
        · rw [h_span_succ]
          exact Submodule.span_mono (Set.subset_insert v_k _)
        · rw [h_span_succ]
          apply Submodule.span_le.mpr
          intro u hu
          rcases hu with rfl | hu_range
          · exact h_mem
          · exact Submodule.subset_span hu_range
    · -- Subcase B: retain `v_k` by appending index `⟨k, hk_lt⟩` to `ι`.
      let ι' : Fin (m + 1) → Fin n := Fin.snoc ι ⟨k, hk_lt⟩
      refine ⟨m + 1, ι', ?_, ?_, ?_, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ ?_ b
        · refine Fin.lastCases ?_ ?_ a
          · intro h_a_lt
            exact False.elim (lt_irrefl _ h_a_lt)
          · intro i _
            simpa [ι', Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def] using h_bound i
        · intro j
          refine Fin.lastCases ?_ ?_ a
          · intro h_a_lt
            exact False.elim (not_lt_of_ge (Fin.le_last (Fin.castSucc j)) h_a_lt)
          · intro i h_a_lt
            have hij : i < j := by
              simpa [Fin.castSucc_lt_castSucc_iff] using h_a_lt
            simpa [ι', Fin.snoc_castSucc] using h_mono hij
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [ι', Fin.snoc_last]
        · intro j
          simpa [ι', Fin.snoc_castSucc] using Nat.lt_succ_of_lt (h_bound j)
      · have h_comp : v ∘ ι' = Fin.snoc (v ∘ ι) v_k := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [ι', v_k, Fin.snoc_last]
          · intro j
            simp [ι', Fin.snoc_castSucc]
        have h_range_snoc :
            Set.range (v ∘ ι') = insert v_k (Set.range (v ∘ ι)) := by
          rw [h_comp]
          ext u
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases ?_ ?_ i
            · left
              simp [Fin.snoc_last]
            · intro j
              right
              exact ⟨j, by simp [Fin.snoc_castSucc]⟩
          · rintro (rfl | ⟨j, rfl⟩)
            · exact ⟨Fin.last m, by simp [Fin.snoc_last]⟩
            · exact ⟨Fin.castSucc j, by simp [Fin.snoc_castSucc]⟩
        rw [h_range_snoc, h_span_succ]
      · have h_comp : v ∘ ι' = Fin.snoc (v ∘ ι) v_k := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simp [ι', v_k, Fin.snoc_last]
          · intro j
            simp [ι', Fin.snoc_castSucc]
        rw [h_comp]
        exact linear_independent_snoc_of_not_mem_span (v ∘ ι) v_k h_li h_mem

-- Zone 5: Primary Target Theorem
/--
Establishes that every finite spanning list `v : Fin n → V` in a vector space `V`
over a field `𝔽` contains an order-preserving sublist `v ∘ ι` (with `StrictMono ι`)
that is linearly independent and spans `V`.
-/
theorem spanning_list_contains_basis
    (n : ℕ)
    (v : Fin n → V)
    (h_span : Submodule.span 𝔽 (Set.range v) = ⊤) :
    ∃ (m : ℕ) (ι : Fin m → Fin n),
      StrictMono ι ∧
      LinearIndependent 𝔽 (v ∘ ι) ∧
      Submodule.span 𝔽 (Set.range (v ∘ ι)) = ⊤ := by
  -- Milestone 1: Apply sequential pruning to the full prefix of length `n`.
  rcases sequential_pruning_invariant (𝔽 := 𝔽) v n le_rfl with
    ⟨m, ι, h_mono, _, h_span_eq, h_li⟩
  have h_top : Submodule.span 𝔽 (Set.range (v ∘ ι)) = ⊤ := by
    let full_v : Fin n → V := fun i => v ⟨i.val, lt_of_lt_of_le i.isLt le_rfl⟩
    have h_full_eq : full_v = v := by
      ext i
      rfl
    calc
      Submodule.span 𝔽 (Set.range (v ∘ ι))
          = Submodule.span 𝔽 (Set.range full_v) := h_span_eq
      _ = Submodule.span 𝔽 (Set.range v) := by
            rw [h_full_eq]
      _ = ⊤ := h_span
  exact ⟨m, ι, h_mono, h_li, h_top⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `spanning_list_contains_basis` are jointly
satisfiable in `ℝ²` by the redundant spanning list `(1, 0), (2, 0), (0, 1)`.
-/
lemma spanning_list_contains_basis_witness :
    ∃ (n : ℕ) (v : Fin n → (Fin 2 → ℝ)),
      0 < n ∧
      Submodule.span ℝ (Set.range v) = ⊤ ∧
      (∃ i j : Fin n, v i ≠ v j) := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![![1, 0], ![2, 0], ![0, 1]]
  refine ⟨3, v, by norm_num, ?_, ?_⟩
  · apply le_antisymm le_top
    intro x _
    have h_e0 : (![1, 0] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h_e1 : (![0, 1] : Fin 2 → ℝ) ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.subset_span ⟨2, rfl⟩
    have h_repr : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [h_repr]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (x 0) h_e0) (Submodule.smul_mem _ (x 1) h_e1)
  · refine ⟨0, 2, ?_⟩
    intro h_eq
    have h0 : (1 : ℝ) = 0 := by
      simpa [v] using congrFun h_eq 0
    norm_num at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.spanning_list_contains_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_list_contains_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2.spanning_list_contains_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spanning_list_contains_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter2
