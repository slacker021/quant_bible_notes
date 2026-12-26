import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Invariance of Span and Linear Independence under Partial-Sum Transformations

Formalization of LA1 Module 2, Chapter 1:
given `v : Fin m → V`, define `w_k = ∑_{j ≤ k} v_j`. Then:
1. `span(w) = span(v)` (`span_partialSum_eq`),
2. `LinearIndependent 𝔽 w ↔ LinearIndependent 𝔽 v` (`linearIndependent_partialSum_iff`).
-/

namespace QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance

open scoped BigOperators

section Defs

variable {V : Type*} [AddCommGroup V] {m : ℕ}

/-- The partial-sum transformation `w_k = v_0 + ⋯ + v_k` (0-indexed). -/
def partialSum (v : Fin m → V) (k : Fin m) : V :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k), v j

lemma partialSum_zero (v : Fin m → V) (hm : 0 < m) :
    partialSum v ⟨0, hm⟩ = v ⟨0, hm⟩ := by
  unfold partialSum
  have hset : Finset.univ.filter (fun j : Fin m => j ≤ ⟨0, hm⟩) = {⟨0, hm⟩} := by
    ext j
    simp [Fin.le_def, Fin.ext_iff]
  rw [hset, Finset.sum_singleton]

lemma partialSum_succ (v : Fin m → V) (k : ℕ) (hk : k + 1 < m) :
    partialSum v ⟨k + 1, hk⟩ = partialSum v ⟨k, by omega⟩ + v ⟨k + 1, hk⟩ := by
  unfold partialSum
  have hset : Finset.univ.filter (fun j : Fin m => j ≤ ⟨k + 1, hk⟩) =
      insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun j : Fin m => j ≤ ⟨k, by omega⟩)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff]
    omega
  have hnotin : ⟨k + 1, hk⟩ ∉ Finset.univ.filter (fun j : Fin m => j ≤ ⟨k, by omega⟩) := by
    simp [Fin.le_def]
  rw [hset, Finset.sum_insert hnotin, add_comm]

lemma vec_eq_sub_partialSum (v : Fin m → V) (k : ℕ) (hk : k + 1 < m) :
    v ⟨k + 1, hk⟩ = partialSum v ⟨k + 1, hk⟩ - partialSum v ⟨k, by omega⟩ := by
  rw [partialSum_succ v k hk, add_sub_cancel_left]

end Defs

section Propositions

variable {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V] {m : ℕ}

/-- **Proposition 1**: The partial-sum vectors have the exact same span as the original vectors. -/
theorem span_partialSum_eq (v : Fin m → V) :
    Submodule.span 𝔽 (Set.range (partialSum v)) = Submodule.span 𝔽 (Set.range v) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    unfold partialSum
    exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨k, hk⟩, rfl⟩
    cases k with
    | zero =>
      rw [← partialSum_zero v hk]
      exact Submodule.subset_span ⟨⟨0, hk⟩, rfl⟩
    | succ k' =>
      rw [vec_eq_sub_partialSum v k' hk]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨⟨k' + 1, hk⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨k', by omega⟩, rfl⟩)

/-- **Proposition 2 (Forward)**: Linear independence of `v` implies that of `partialSum v`. -/
theorem linearIndependent_partialSum_of_linearIndependent (v : Fin m → V)
    (hv : LinearIndependent 𝔽 v) :
    LinearIndependent 𝔽 (partialSum v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha
  have hswap : ∑ k : Fin m, a k • partialSum v k =
      ∑ j : Fin m, (∑ k ∈ Finset.univ.filter (fun k : Fin m => j ≤ k), a k) • v j := by
    calc ∑ k : Fin m, a k • partialSum v k
        = ∑ k : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ k), a k • v j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold partialSum
            rw [Finset.smul_sum]
      _ = ∑ k : Fin m, ∑ j : Fin m, if j ≤ k then a k • v j else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ j : Fin m, ∑ k : Fin m, if j ≤ k then a k • v j else 0 := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j ≤ k), a k • v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ j : Fin m, (∑ k ∈ Finset.univ.filter (fun k : Fin m => j ≤ k), a k) • v j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum_smul : ∀ s : Finset (Fin m),
                (∑ k ∈ s, a k) • v j = ∑ k ∈ s, a k • v j := fun s =>
              Finset.induction_on s (by simp) fun x s hx ih => by
                simp [Finset.sum_insert hx, add_smul, ih]
            exact (hsum_smul _).symm
  rw [hswap] at ha
  have hc := hv _ ha
  intro ⟨j, hj⟩
  by_cases hlast : j + 1 < m
  · have h1 := hc ⟨j, hj⟩
    have h2 := hc ⟨j + 1, hlast⟩
    have hsplit : Finset.univ.filter (fun k : Fin m => ⟨j, hj⟩ ≤ k) =
        insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin m => ⟨j + 1, hlast⟩ ≤ k)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff]
      omega
    have hnotin : ⟨j, hj⟩ ∉ Finset.univ.filter (fun k : Fin m => ⟨j + 1, hlast⟩ ≤ k) := by
      simp [Fin.le_def]
    rw [hsplit, Finset.sum_insert hnotin, h2, add_zero] at h1
    exact h1
  · have h1 := hc ⟨j, hj⟩
    have hsingle : Finset.univ.filter (fun k : Fin m => ⟨j, hj⟩ ≤ k) = {⟨j, hj⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [hsingle, Finset.sum_singleton] at h1
    exact h1

/-- **Proposition 2 (Converse)**: Linear independence of `partialSum v` implies that of `v`. -/
theorem linearIndependent_of_linearIndependent_partialSum (v : Fin m → V)
    (hw : LinearIndependent 𝔽 (partialSum v)) :
    LinearIndependent 𝔽 v := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro b hb
  let d : Fin m → 𝔽 := fun k =>
    if h : k.val + 1 < m then b k - b ⟨k.val + 1, h⟩ else b k
  have hsum : ∑ k : Fin m, d k • partialSum v k = ∑ k : Fin m, b k • v k := by
    have hterm : ∀ k : Fin m,
        v k = partialSum v k - if h : 0 < k.val then partialSum v ⟨k.val - 1, by omega⟩ else 0 := by
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp [partialSum_zero v hk]
      | succ k' =>
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        exact vec_eq_sub_partialSum v k' hk
    calc ∑ k : Fin m, d k • partialSum v k
        = ∑ k : Fin m, (b k • partialSum v k -
            if h : k.val + 1 < m then b ⟨k.val + 1, h⟩ • partialSum v k else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [d]
            split_ifs with h
            · rw [sub_smul]
            · simp
      _ = ∑ k : Fin m, b k • partialSum v k -
          ∑ k : Fin m, (if h : k.val + 1 < m then b ⟨k.val + 1, h⟩ • partialSum v k else 0) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ k : Fin m, b k • partialSum v k -
          ∑ k : Fin m, (if h : 0 < k.val then b k • partialSum v ⟨k.val - 1, by omega⟩ else 0) := by
            congr 1
            cases m with
            | zero => simp
            | succ n =>
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
              simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, add_zero,
                Fin.val_zero, zero_add]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_pos, ↓reduceDIte,
                Nat.add_sub_cancel, show k.val + 1 < n + 1 by omega]
              rfl
      _ = ∑ k : Fin m, b k • (partialSum v k -
            if h : 0 < k.val then partialSum v ⟨k.val - 1, by omega⟩ else 0) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_sub]
            split_ifs <;> simp
      _ = ∑ k : Fin m, b k • v k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← hterm k]
  rw [hb] at hsum
  have hd := hw d hsum
  -- Back-substitution by induction on `s = m - 1 - k.val`
  have hback : ∀ s : ℕ, ∀ k : Fin m, m - 1 - k.val = s → b k = 0 := by
    intro s
    induction s with
    | zero =>
      intro k hk
      have hnot : ¬(k.val + 1 < m) := by omega
      have hdk := hd k
      simp only [d, hnot, ↓reduceDIte] at hdk
      exact hdk
    | succ s ih =>
      intro k hk
      have hlt : k.val + 1 < m := by omega
      have hnext : b ⟨k.val + 1, hlt⟩ = 0 := ih ⟨k.val + 1, hlt⟩ (by dsimp; omega)
      have hdk := hd k
      simp only [d, hlt, ↓reduceDIte, hnext, sub_zero] at hdk
      exact hdk
  intro k
  exact hback (m - 1 - k.val) k rfl

/-- **Proposition 2**: The partial-sum vectors are linearly independent iff the original are. -/
theorem linearIndependent_partialSum_iff (v : Fin m → V) :
    LinearIndependent 𝔽 (partialSum v) ↔ LinearIndependent 𝔽 v :=
  ⟨linearIndependent_of_linearIndependent_partialSum v,
   linearIndependent_partialSum_of_linearIndependent v⟩

/-- Non-degenerate witness from the preamble: `V = 𝔽 × 𝔽`, `v_0 = (1, 0)`, `v_1 = (0, 1)`. -/
def witnessVec : Fin 2 → 𝔽 × 𝔽
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)

lemma witness_partialSum_zero : partialSum (witnessVec (𝔽 := 𝔽)) ⟨0, by omega⟩ = (1, 0) := by
  rw [partialSum_zero]
  rfl

lemma witness_partialSum_one : partialSum (witnessVec (𝔽 := 𝔽)) ⟨1, by omega⟩ = (1, 1) := by
  rw [partialSum_succ (witnessVec (𝔽 := 𝔽)) 0 (by omega), partialSum_zero]
  simp [witnessVec]

end Propositions

end QuantBible.LinearAnalysis1.Module2.Chapter1.PartialSumInvariance
