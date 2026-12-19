-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Countable

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 4 - Cardinality of Sets
# Target: Proposition: Union of Countable Sets
# Markdown Proof: [[Proof of the Union of Countable Sets]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.4 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The index type `I` carries `[Countable I]`, which encompasses both finite and
  countably infinite index sets.
  Additional Lean-only technical typeclasses (if any): `[Countable I]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas

/--
Computes the zero-indexed Cantor zig-zag pairing index of the pair `(i, j)`.
Shifting both coordinates by `1` recovers the one-indexed formula
`((i + j - 2) * (i + j - 1)) / 2 + j`.
-/
private def cantorPair (i j : ℕ) : ℕ :=
  (i + j) * (i + j + 1) / 2 + j

/--
Enumerates `ℕ × ℕ` along finite anti-diagonals of constant coordinate sum
`i + j`, ordered by decreasing first coordinate `i`.
-/
private def cantorUnpair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    match cantorUnpair n with
    | (0, j) => (j + 1, 0)
    | (i + 1, j) => (i, j + 1)

/--
Verifies the anti-diagonal step identity advancing from `(i + 1, j)` to
`(i, j + 1)` under `cantorPair`.
-/
private lemma cantorPair_diag_step (i j : ℕ) :
    cantorPair i (j + 1) = cantorPair (i + 1) j + 1 := by
  unfold cantorPair
  have h_sum : i + (j + 1) = i + 1 + j := by omega
  rw [h_sum]
  omega

/--
Verifies the anti-diagonal wrap identity advancing from `(0, k)` to
`(k + 1, 0)` under `cantorPair`.
-/
private lemma cantorPair_wrap_step (k : ℕ) :
    cantorPair (k + 1) 0 = cantorPair 0 k + 1 := by
  unfold cantorPair
  have h_mul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
    calc
      (k + 1) * (k + 1 + 1) = (k + 1) * (k + 2) := rfl
      _ = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_add]
      _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
  have h_div : (k * (k + 1) + 2 * (k + 1)) / 2 = k * (k + 1) / 2 + (k + 1) := by
    exact Nat.add_mul_div_left (k * (k + 1)) (k + 1) (by omega)
  simp only [Nat.add_zero, Nat.zero_add]
  rw [h_mul, h_div]
  omega

/--
Shows by induction on the anti-diagonal sum `k` and second coordinate `j` that
`cantorUnpair` is a left inverse of `cantorPair` on every anti-diagonal.
-/
private lemma cantorUnpair_pair_aux :
    ∀ k j : ℕ, j ≤ k → cantorUnpair (cantorPair (k - j) j) = (k - j, j)
  | 0, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | k + 1, 0, _ => by
    rw [Nat.sub_zero, cantorPair_wrap_step k]
    have h_prev : cantorUnpair (cantorPair 0 k) = (0, k) := by
      have h := cantorUnpair_pair_aux k k le_rfl
      simpa only [Nat.sub_self] using h
    simp only [cantorUnpair, h_prev]
  | k + 1, j + 1, hj => by
    have h_le : j ≤ k := by omega
    have h_sub : k + 1 - (j + 1) = k - j := by omega
    have h_sub_prev : k + 1 - j = k - j + 1 := by omega
    rw [h_sub, cantorPair_diag_step (k - j) j]
    have h_prev : cantorUnpair (cantorPair (k - j + 1) j) = (k - j + 1, j) := by
      have h := cantorUnpair_pair_aux (k + 1) j (by omega)
      simpa only [h_sub_prev] using h
    simp only [cantorUnpair, h_prev]

/--
Establishes that `cantorUnpair` is a left inverse of `cantorPair` on `ℕ × ℕ`.
-/
private lemma cantorUnpair_pair (i j : ℕ) :
    cantorUnpair (cantorPair i j) = (i, j) := by
  have h := cantorUnpair_pair_aux (i + j) j (by omega)
  simpa only [Nat.add_sub_cancel] using h

/--
Proves that a countably infinite union of non-empty countable sets is countable
by enumerating the two-dimensional sequence array along Cantor anti-diagonals
and assigning to each element its minimal index in the resulting sequence.
-/
private lemma countable_union_nat_nonempty
    {α : Type*}
    (A : ℕ → Set α)
    (h_countable : ∀ i : ℕ, (A i).Countable)
    (h_nonempty : ∀ i : ℕ, (A i).Nonempty) :
    (⋃ i : ℕ, A i).Countable := by
  classical
  -- Milestone 1: Enumerate each non-empty countable set as a sequence indexed by `ℕ`.
  have h_seq : ∀ i : ℕ, ∃ f : ℕ → α, Set.range f = A i := by
    intro i
    obtain ⟨f, hf⟩ := (h_countable i).exists_eq_range (h_nonempty i)
    exact ⟨f, hf.symm⟩
  choose a ha_range using h_seq
  -- Milestone 2: Concatenate the array along Cantor anti-diagonals into a surjection `φ`.
  let U : Set α := ⋃ i : ℕ, A i
  let φ : ℕ → U := fun n =>
    let p := cantorUnpair n
    ⟨a p.1 p.2, by
      refine Set.mem_iUnion.mpr ⟨p.1, ?_⟩
      rw [← ha_range p.1]
      exact ⟨p.2, rfl⟩⟩
  have hφ_surj : Function.Surjective φ := by
    intro ⟨u, hu⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    rw [← ha_range i] at hi
    obtain ⟨j, hj⟩ := hi
    refine ⟨cantorPair i j, ?_⟩
    apply Subtype.ext
    change a (cantorUnpair (cantorPair i j)).1 (cantorUnpair (cantorPair i j)).2 = u
    rw [cantorUnpair_pair i j]
    exact hj
  -- Milestone 3: Assign each `u ∈ U` the minimal index `ι u` where `φ (ι u) = u`.
  let ι : U → ℕ := fun u => Nat.find (hφ_surj u)
  have hι_spec : ∀ u : U, φ (ι u) = u := fun u => Nat.find_spec (hφ_surj u)
  have hι_inj : Function.Injective ι := by
    intro u₁ u₂ h_eq
    calc
      u₁ = φ (ι u₁) := (hι_spec u₁).symm
      _ = φ (ι u₂) := by rw [h_eq]
      _ = u₂ := hι_spec u₂
  -- Milestone 4: Injectivity into `ℕ` implies that `U` is countable.
  exact Set.countable_coe_iff.mp hι_inj.countable

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that the union of a non-empty finite or countably infinite family
of at most countable sets is at most countable.
-/
theorem countable_union_of_countable
    {α : Type*}
    {I : Type*}
    [Countable I]
    (h_nonempty : Nonempty I)
    (A : I → Set α)
    (h_countable : ∀ i : I, (A i).Countable) :
    (⋃ i : I, A i).Countable := by
  classical
  -- Milestone 1: Handle the degenerate case where every set in the family is empty.
  by_cases h_any : ∃ i₀ : I, (A i₀).Nonempty
  · obtain ⟨i₀, hi₀_nonempty⟩ := h_any
    -- Milestone 2: Replace any empty member with `A i₀` without changing the union.
    let B : I → Set α := fun i => if (A i).Nonempty then A i else A i₀
    have h_union_eq : (⋃ i : I, A i) = ⋃ i : I, B i := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hx⟩
        refine ⟨i, ?_⟩
        have hAi : (A i).Nonempty := ⟨x, hx⟩
        simpa only [B, hAi, ↓reduceIte] using hx
      · rintro ⟨i, hx⟩
        by_cases hAi : (A i).Nonempty
        · refine ⟨i, ?_⟩
          simpa only [B, hAi, ↓reduceIte] using hx
        · refine ⟨i₀, ?_⟩
          simpa only [B, hAi, ↓reduceIte] using hx
    -- Milestone 3: Surject `ℕ` onto the non-empty countable index type `I`.
    obtain ⟨g, hg_surj⟩ := exists_surjective_nat I
    let C : ℕ → Set α := fun n => B (g n)
    have hC_countable : ∀ n : ℕ, (C n).Countable := by
      intro n
      by_cases hA : (A (g n)).Nonempty
      · simpa only [C, B, hA, ↓reduceIte] using h_countable (g n)
      · simpa only [C, B, hA, ↓reduceIte] using h_countable i₀
    have hC_nonempty : ∀ n : ℕ, (C n).Nonempty := by
      intro n
      by_cases hA : (A (g n)).Nonempty
      · simp only [C, B, hA, ↓reduceIte]
      · simpa only [C, B, hA, ↓reduceIte] using hi₀_nonempty
    have h_union_nat : (⋃ i : I, B i) = ⋃ n : ℕ, C n := by
      ext x
      simp only [Set.mem_iUnion, C]
      constructor
      · rintro ⟨i, hx⟩
        obtain ⟨n, rfl⟩ := hg_surj i
        exact ⟨n, hx⟩
      · rintro ⟨n, hx⟩
        exact ⟨g n, hx⟩
    -- Milestone 4: Apply the countably infinite non-empty family result.
    rw [h_union_eq, h_union_nat]
    exact countable_union_nat_nonempty C hC_countable hC_nonempty
  · -- Every `A i` is empty, so the union is empty and therefore countable.
    have h_empty : (⋃ i : I, A i) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, hx⟩
      exact h_any ⟨i, ⟨x, hx⟩⟩
    rw [h_empty]
    exact Set.countable_empty

/--
Establishes that if a finite or countably infinite family of at most countable
sets contains at least one infinite member, then its union is both countable
and infinite.
-/
theorem union_of_countable_with_infinite_member
    {α : Type*}
    {I : Type*}
    [Countable I]
    (A : I → Set α)
    (h_countable : ∀ i : I, (A i).Countable)
    (h_exists_inf : ∃ i₀ : I, (A i₀).Infinite) :
    (⋃ i : I, A i).Countable ∧ (⋃ i : I, A i).Infinite := by
  obtain ⟨i₀, hi₀_inf⟩ := h_exists_inf
  have h_nonempty : Nonempty I := ⟨i₀⟩
  have h_union_countable : (⋃ i : I, A i).Countable :=
    countable_union_of_countable h_nonempty A h_countable
  have h_sub : A i₀ ⊆ ⋃ i : I, A i := Set.subset_iUnion A i₀
  have h_union_inf : (⋃ i : I, A i).Infinite := hi₀_inf.mono h_sub
  exact ⟨h_union_countable, h_union_inf⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that all premises of `countable_union_of_countable` are jointly
satisfiable by a non-degenerate family of distinct non-empty countable subsets
of `ℕ`.
-/
lemma countable_union_of_countable_witness :
    ∃ (A : ℕ → Set ℕ),
      Nonempty ℕ ∧
      (∀ i : ℕ, (A i).Countable) ∧
      (⋃ i : ℕ, A i).Nonempty ∧
      (∃ i₁ i₂ : ℕ, A i₁ ≠ A i₂) := by
  refine ⟨fun i => {i, i + 1}, ⟨0⟩, ?_, ?_, ?_⟩
  · intro i
    exact (Set.finite_singleton i |>.union (Set.finite_singleton (i + 1))).countable
  · exact ⟨0, Set.mem_iUnion.mpr ⟨0, by simp⟩⟩
  · refine ⟨0, 2, ?_⟩
    intro h_eq
    have h0 : (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by simp
    have h0' : (0 : ℕ) ∈ ({2, 3} : Set ℕ) := by
      have : ({0, 1} : Set ℕ) = {2, 3} := h_eq
      rwa [← this]
    simp at h0'

/--
Certifies that all premises of `union_of_countable_with_infinite_member` are
jointly satisfiable by a family of distinct infinite tails of `ℕ`.
-/
lemma union_of_countable_with_infinite_member_witness :
    ∃ (A : ℕ → Set ℕ),
      (∀ i : ℕ, (A i).Countable) ∧
      (∃ i₀ : ℕ, (A i₀).Infinite) ∧
      (⋃ i : ℕ, A i).Nonempty ∧
      (∃ i₁ i₂ : ℕ, A i₁ ≠ A i₂) := by
  refine ⟨fun i => Set.Ici i, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Set.to_countable (Set.Ici i)
  · refine ⟨0, ?_⟩
    exact Set.infinite_of_injective_forall_mem Function.injective_id (fun n => Nat.zero_le n)
  · exact ⟨0, Set.mem_iUnion.mpr ⟨0, Set.mem_Ici.mpr le_rfl⟩⟩
  · refine ⟨0, 1, ?_⟩
    intro h_eq
    have h0 : (0 : ℕ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
    have h0' : (0 : ℕ) ∈ Set.Ici 1 := by
      have h_eq' : Set.Ici (0 : ℕ) = Set.Ici 1 := h_eq
      rwa [← h_eq']
    simp at h0'

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.countable_union_of_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_union_of_countable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.union_of_countable_with_infinite_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_of_countable_with_infinite_member

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.countable_union_of_countable_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countable_union_of_countable_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.union_of_countable_with_infinite_member_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_of_countable_with_infinite_member_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
