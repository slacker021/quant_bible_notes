-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces / Chapter 1
# Target: Proposition 1, 2, and 3: Decreasing Chain and Stabilization of Ranges of Operator Powers
# Markdown Proof: [[Proof of Decreasing Chain and Stabilization of Ranges of Operator Powers]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 8.3–8.5
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to an arbitrary field `𝔽` (`[Field 𝔽]`) instead of restricting to `ℝ` or `ℂ`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  and (for Proposition 3) `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 3: Shared ambient spaces and canonical typeclasses
variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

section Proposition1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the one-step inclusion `range (T ^ (k + 1)) ≤ range (T ^ k)` for any
linear operator `T` and nonnegative integer `k`.
-/
private lemma range_pow_succ_le (T : Module.End 𝔽 V) (k : ℕ) :
    LinearMap.range (T ^ (k + 1)) ≤ LinearMap.range (T ^ k) := by
  intro w hw
  rcases hw with ⟨v, rfl⟩
  refine ⟨T v, ?_⟩
  rw [pow_succ, mul_apply_eq_comp]

-- Zone 5: Proposition 1
/--
Establishes that the ranges of nonnegative powers of a linear operator `T` form a
decreasing chain of `T`-invariant subspaces starting from the whole ambient space `⊤`.
-/
theorem decreasing_chain_of_ranges (T : Module.End 𝔽 V) :
    LinearMap.range (T ^ (0 : ℕ)) = ⊤ ∧
    (∀ k : ℕ, ∀ u ∈ LinearMap.range (T ^ k), T u ∈ LinearMap.range (T ^ k)) ∧
    (∀ k : ℕ, LinearMap.range (T ^ (k + 1)) ≤ LinearMap.range (T ^ k)) ∧
    (∀ r k : ℕ, k ≤ r → LinearMap.range (T ^ r) ≤ LinearMap.range (T ^ k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Milestone 1: `range (T ^ 0) = ⊤` because `T ^ 0 = id`.
    rw [pow_zero]
    exact LinearMap.range_eq_top.mpr Function.surjective_id
  · -- Milestone 2: `range (T ^ k)` is `T`-invariant.
    intro k u hu
    rcases hu with ⟨v, rfl⟩
    refine ⟨T v, ?_⟩
    calc
      (T ^ k) (T v) = (T ^ k * T) v := rfl
      _ = (T ^ (k + 1)) v := by rw [pow_succ]
      _ = (T * T ^ k) v := by rw [pow_succ']
      _ = T ((T ^ k) v) := rfl
  · -- Milestone 3: One-step inclusion `range (T ^ (k + 1)) ≤ range (T ^ k)`.
    exact range_pow_succ_le T
  · -- Milestone 4: Multi-step inclusion by induction on `r - k`.
    intro r k hkr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkr
    induction d with
    | zero =>
      simp
    | succ d ih =>
      have h_step : LinearMap.range (T ^ (k + d + 1)) ≤ LinearMap.range (T ^ (k + d)) :=
        range_pow_succ_le T (k + d)
      exact le_trans h_step (ih (Nat.le_add_right k d))

end Proposition1

section Proposition2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the one-step propagation property: if `range (T ^ j) = range (T ^ (j + 1))`,
then `range (T ^ (j + 1)) = range (T ^ (j + 2))`.
-/
private lemma range_stabilization_step (T : Module.End 𝔽 V) (j : ℕ)
    (h_eq : LinearMap.range (T ^ j) = LinearMap.range (T ^ (j + 1))) :
    LinearMap.range (T ^ (j + 1)) = LinearMap.range (T ^ (j + 2)) := by
  apply le_antisymm
  · intro w hw
    rcases hw with ⟨v, rfl⟩
    have h_mem : (T ^ j) v ∈ LinearMap.range (T ^ j) := ⟨v, rfl⟩
    rw [h_eq] at h_mem
    rcases h_mem with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc
      (T ^ (j + 2)) u = (T * T ^ (j + 1)) u := by rw [pow_succ']
      _ = T ((T ^ (j + 1)) u) := rfl
      _ = T ((T ^ j) v) := by rw [hu]
      _ = (T * T ^ j) v := rfl
      _ = (T ^ (j + 1)) v := by rw [pow_succ']
  · exact range_pow_succ_le T (j + 1)

-- Zone 5: Proposition 2
/--
Establishes that once two consecutive ranges of powers of `T` coincide at index `m`,
every subsequent range `range (T ^ k)` for `k ≥ m` equals `range (T ^ m)`.
-/
theorem range_stabilization_from (T : Module.End 𝔽 V) (m : ℕ)
    (h_eq : LinearMap.range (T ^ m) = LinearMap.range (T ^ (m + 1))) :
    ∀ k : ℕ, m ≤ k → LinearMap.range (T ^ k) = LinearMap.range (T ^ m) := by
  have h_chain : ∀ d : ℕ,
      LinearMap.range (T ^ (m + d)) = LinearMap.range (T ^ (m + d + 1)) ∧
      LinearMap.range (T ^ (m + d)) = LinearMap.range (T ^ m) := by
    intro d
    induction d with
    | zero =>
      exact ⟨h_eq, rfl⟩
    | succ d ih =>
      have h_next : LinearMap.range (T ^ (m + d + 1)) = LinearMap.range (T ^ (m + d + 2)) :=
        range_stabilization_step T (m + d) ih.1
      have h_eq_m : LinearMap.range (T ^ (m + d + 1)) = LinearMap.range (T ^ m) :=
        ih.1.symm.trans ih.2
      exact ⟨h_next, h_eq_m⟩
  intro k hmk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  exact (h_chain d).2

end Proposition2

section Proposition3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the one-step inclusion `ker (T ^ k) ≤ ker (T ^ (k + 1))`.
-/
private lemma ker_pow_le_succ (T : Module.End 𝔽 V) (k : ℕ) :
    LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1)) := by
  intro v hv
  simp only [LinearMap.mem_ker] at hv ⊢
  calc
    (T ^ (k + 1)) v = (T * T ^ k) v := by rw [pow_succ']
    _ = T ((T ^ k) v) := rfl
    _ = T 0 := by rw [hv]
    _ = 0 := T.map_zero

-- Zone 5: Proposition 3
/--
On a finite-dimensional vector space `V` with `n := finrank 𝔽 V`, establishes that
for every `k : ℕ`, `ker (T ^ k) = ker (T ^ (k + 1))` holds if and only if
`range (T ^ k) = range (T ^ (k + 1))`, and consequently `range (T ^ k) = range (T ^ n)`
for all `k ≥ n`.
-/
theorem range_stabilization_at_finrank [FiniteDimensional 𝔽 V] (T : Module.End 𝔽 V) :
    (∀ k : ℕ,
      LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1)) ↔
      LinearMap.range (T ^ k) = LinearMap.range (T ^ (k + 1))) ∧
    (∀ k : ℕ, Module.finrank 𝔽 V ≤ k →
      LinearMap.range (T ^ k) = LinearMap.range (T ^ Module.finrank 𝔽 V)) := by
  -- Milestone 1: Kernel stabilization is equivalent to range stabilization via rank-nullity.
  have h_iff : ∀ k : ℕ,
      LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1)) ↔
      LinearMap.range (T ^ k) = LinearMap.range (T ^ (k + 1)) := by
    intro k
    have h_rn_k :
        Module.finrank 𝔽 (LinearMap.range (T ^ k)) +
        Module.finrank 𝔽 (LinearMap.ker (T ^ k)) = Module.finrank 𝔽 V :=
      LinearMap.finrank_range_add_finrank_ker (T ^ k)
    have h_rn_k1 :
        Module.finrank 𝔽 (LinearMap.range (T ^ (k + 1))) +
        Module.finrank 𝔽 (LinearMap.ker (T ^ (k + 1))) = Module.finrank 𝔽 V :=
      LinearMap.finrank_range_add_finrank_ker (T ^ (k + 1))
    constructor
    · intro h_ker
      have h_dim_ker :
          Module.finrank 𝔽 (LinearMap.ker (T ^ k)) =
          Module.finrank 𝔽 (LinearMap.ker (T ^ (k + 1))) := by
        rw [h_ker]
      have h_dim_range :
          Module.finrank 𝔽 (LinearMap.range (T ^ (k + 1))) =
          Module.finrank 𝔽 (LinearMap.range (T ^ k)) := by
        omega
      exact (Submodule.eq_of_le_of_finrank_eq (range_pow_succ_le T k) h_dim_range).symm
    · intro h_range
      have h_dim_range :
          Module.finrank 𝔽 (LinearMap.range (T ^ k)) =
          Module.finrank 𝔽 (LinearMap.range (T ^ (k + 1))) := by
        rw [h_range]
      have h_dim_ker :
          Module.finrank 𝔽 (LinearMap.ker (T ^ k)) =
          Module.finrank 𝔽 (LinearMap.ker (T ^ (k + 1))) := by
        omega
      exact Submodule.eq_of_le_of_finrank_eq (ker_pow_le_succ T k) h_dim_ker
  refine ⟨h_iff, ?_⟩
  -- Milestone 2: There exists `m ≤ finrank 𝔽 V` where the kernel chain stabilizes.
  set n := Module.finrank 𝔽 V with hn_def
  have h_exists_m : ∃ m ≤ n, LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1)) := by
    by_contra h_none
    push Not at h_none
    have h_strict : ∀ j ≤ n,
        Module.finrank 𝔽 (LinearMap.ker (T ^ j)) <
        Module.finrank 𝔽 (LinearMap.ker (T ^ (j + 1))) := by
      intro j hj
      have h_lt : LinearMap.ker (T ^ j) < LinearMap.ker (T ^ (j + 1)) :=
        lt_of_le_of_ne (ker_pow_le_succ T j) (h_none j hj)
      exact Submodule.finrank_lt_finrank_of_lt h_lt
    have h_ge : ∀ j ≤ n + 1, j ≤ Module.finrank 𝔽 (LinearMap.ker (T ^ j)) := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have h1 : j ≤ Module.finrank 𝔽 (LinearMap.ker (T ^ j)) := ih (Nat.le_of_succ_le hj)
        have h2 :
            Module.finrank 𝔽 (LinearMap.ker (T ^ j)) <
            Module.finrank 𝔽 (LinearMap.ker (T ^ (j + 1))) :=
          h_strict j (Nat.le_of_succ_le_succ hj)
        omega
    have h_bound : Module.finrank 𝔽 (LinearMap.ker (T ^ (n + 1))) ≤ n :=
      Submodule.finrank_le (LinearMap.ker (T ^ (n + 1)))
    have h_contr : n + 1 ≤ n := le_trans (h_ge (n + 1) le_rfl) h_bound
    omega
  -- Milestone 3: Propagate stabilization from `m` to `n` and every `k ≥ n`.
  rcases h_exists_m with ⟨m, hmn, h_ker_m⟩
  have h_range_m : LinearMap.range (T ^ m) = LinearMap.range (T ^ (m + 1)) :=
    (h_iff m).mp h_ker_m
  intro k hnk
  have h_k_eq_m : LinearMap.range (T ^ k) = LinearMap.range (T ^ m) :=
    range_stabilization_from T m h_range_m k (le_trans hmn hnk)
  have h_n_eq_m : LinearMap.range (T ^ n) = LinearMap.range (T ^ m) :=
    range_stabilization_from T m h_range_m n hmn
  exact h_k_eq_m.trans h_n_eq_m.symm

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the operator `T(x₀, x₁, x₂) = (x₁, 0, x₂)` on `Fin 3 → ℝ` is a
non-degenerate witness satisfying `range (T^0) ≠ range (T^1)`,
`range (T^1) ≠ range (T^2)`, and `range (T^2) = range (T^3)`.
-/
lemma decreasing_chain_of_ranges_witness :
    ∃ T : Module.End ℝ (Fin 3 → ℝ),
      LinearMap.range (T ^ (0 : ℕ)) ≠ LinearMap.range (T ^ (1 : ℕ)) ∧
      LinearMap.range (T ^ (1 : ℕ)) ≠ LinearMap.range (T ^ (2 : ℕ)) ∧
      LinearMap.range (T ^ (2 : ℕ)) = LinearMap.range (T ^ (3 : ℕ)) := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 1, 0, x 2]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro h_eq
    have h_mem : (![0, 1, 0] : Fin 3 → ℝ) ∈ LinearMap.range (T ^ (0 : ℕ)) := by
      exact ⟨![0, 1, 0], by simp⟩
    rw [h_eq] at h_mem
    rcases h_mem with ⟨v, hv⟩
    have h1 := congr_fun hv 1
    simp [T] at h1
  · intro h_eq
    have h_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ LinearMap.range (T ^ (1 : ℕ)) := by
      refine ⟨![0, 1, 0], ?_⟩
      ext i
      fin_cases i <;> simp [T]
    rw [h_eq] at h_mem
    rcases h_mem with ⟨v, hv⟩
    have h0 := congr_fun hv 0
    simp [pow_succ, T] at h0
  · apply le_antisymm
    · intro w hw
      rcases hw with ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      ext i
      fin_cases i <;> simp [pow_succ, T]
    · exact range_pow_succ_le T 2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.decreasing_chain_of_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decreasing_chain_of_ranges

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.range_stabilization_from' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_stabilization_from

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.range_stabilization_at_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_stabilization_at_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.decreasing_chain_of_ranges_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decreasing_chain_of_ranges_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
