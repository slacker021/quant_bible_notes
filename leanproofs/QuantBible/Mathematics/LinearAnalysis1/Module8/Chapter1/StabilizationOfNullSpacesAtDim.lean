-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Stabilization of Null Spaces at Ambient Dimension
# Markdown Proof: [[Proof of Stabilization of Null Spaces at Ambient Dimension]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.4
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the null space of `T ^ j` is contained in the null space of `T ^ (j + 1)`
for every natural number `j`.
-/
private lemma ker_pow_le_succ
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (j : ℕ) :
    LinearMap.ker (T ^ j) ≤ LinearMap.ker (T ^ (j + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [pow_succ', mul_apply_eq_comp, hv, map_zero]

/--
Establishes that once `ker (T ^ m) = ker (T ^ (m + 1))`, every higher power
shares the same null space.
-/
private lemma ker_pow_stabilize_of_eq
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (m : ℕ)
    (h_eq : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1))) :
    ∀ k : ℕ, m ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp
  | succ d ih =>
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have h_step : T v ∈ LinearMap.ker (T ^ (m + d)) := by
        rw [LinearMap.mem_ker]
        have h_pow : (T ^ (m + d)) (T v) = (T ^ (m + (d + 1))) v := by
          have h_exp : m + (d + 1) = (m + d) + 1 := by omega
          rw [h_exp, pow_succ, mul_apply_eq_comp]
        rw [h_pow, hv]
      rw [ih (Nat.le_add_right m d)] at h_step
      have h_in_m1 : v ∈ LinearMap.ker (T ^ (m + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
        exact LinearMap.mem_ker.mp h_step
      rwa [← h_eq] at h_in_m1
    · rw [← ih (Nat.le_add_right m d)]
      exact ker_pow_le_succ T (m + d)

/--
Establishes that if `ker (T ^ n) ≠ ker (T ^ (n + 1))`, then every inclusion
`ker (T ^ k) < ker (T ^ (k + 1))` for `k ≤ n` is strict.
-/
private lemma ker_pow_strict_chain
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (n : ℕ)
    (h_ne : LinearMap.ker (T ^ n) ≠ LinearMap.ker (T ^ (n + 1))) :
    ∀ k : ℕ, k ≤ n → LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) := by
  intro k hk
  refine lt_of_le_of_ne (ker_pow_le_succ T k) ?_
  intro h_eq
  have h_stab := ker_pow_stabilize_of_eq T k h_eq
  have h1 : LinearMap.ker (T ^ n) = LinearMap.ker (T ^ k) := h_stab n hk
  have h2 : LinearMap.ker (T ^ (n + 1)) = LinearMap.ker (T ^ k) := h_stab (n + 1) (by omega)
  exact h_ne (h1.trans h2.symm)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any linear operator `T` on a finite-dimensional vector space `V`
of dimension `n := Module.finrank 𝔽 V`, the ascending chain of null spaces stabilizes at or
before exponent `n`, and in particular `ker (T ^ k) = ker (T ^ n)` for all `k ≥ n`.
-/
theorem stabilization_of_null_spaces_at_dim
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V) :
    (∃ m : ℕ,
      m ≤ Module.finrank 𝔽 V ∧
      LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1)) ∧
      (∀ j : ℕ, j < m → LinearMap.ker (T ^ j) ≠ LinearMap.ker (T ^ (j + 1))) ∧
      (∀ k : ℕ, m ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m))) ∧
    (∀ k : ℕ, Module.finrank 𝔽 V ≤ k →
      LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (Module.finrank 𝔽 V))) := by
  set n := Module.finrank 𝔽 V with hn_def
  -- Milestone 1: Prove `ker (T ^ n) = ker (T ^ (n + 1))`.
  have h_eq_n : LinearMap.ker (T ^ n) = LinearMap.ker (T ^ (n + 1)) := by
    by_cases h_zero : n = 0
    · -- Boundary case: dim V = 0 implies every subspace equals the trivial subspace.
      have h_sub : Subsingleton V := Module.finrank_zero_iff.mp (hn_def ▸ h_zero)
      ext v
      simp [Subsingleton.elim v 0]
    · -- Main case: n ≥ 1. Argue by contradiction from strict inclusion up to n + 1.
      by_contra h_ne
      have h_strict := ker_pow_strict_chain T n h_ne
      -- Milestone 2: Strict inclusion implies dimension increases by at least 1 at each step.
      have h_dim_step : ∀ k : ℕ, k ≤ n →
          Module.finrank 𝔽 (LinearMap.ker (T ^ k)) + 1 ≤
            Module.finrank 𝔽 (LinearMap.ker (T ^ (k + 1))) := by
        intro k hk
        exact Submodule.finrank_lt_finrank_of_lt (h_strict k hk)
      -- Milestone 3: Sum the step inequalities from k = 0 to k = n by induction.
      have h_dim_lower : ∀ k : ℕ, k ≤ n + 1 →
          k ≤ Module.finrank 𝔽 (LinearMap.ker (T ^ k)) := by
        intro k hk
        induction k with
        | zero =>
          exact Nat.zero_le _
        | succ k ih =>
          have hk_le : k ≤ n := by omega
          have h_prev : k ≤ Module.finrank 𝔽 (LinearMap.ker (T ^ k)) := ih (by omega)
          have h_step := h_dim_step k hk_le
          omega
      -- Milestone 4: Compare lower bound `n + 1` with ambient dimension upper bound `n`.
      have h_lower : n + 1 ≤ Module.finrank 𝔽 (LinearMap.ker (T ^ (n + 1))) :=
        h_dim_lower (n + 1) le_rfl
      have h_upper : Module.finrank 𝔽 (LinearMap.ker (T ^ (n + 1))) ≤ n :=
        hn_def ▸ Submodule.finrank_le (LinearMap.ker (T ^ (n + 1)))
      omega
  -- Milestone 5: Deduce part 2 directly from stabilization at n.
  have h_part2 : ∀ k : ℕ, n ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ n) :=
    ker_pow_stabilize_of_eq T n h_eq_n
  -- Milestone 6: Extract the minimal stabilization index m ≤ n for part 1.
  classical
  have h_exists : ∃ j : ℕ, LinearMap.ker (T ^ j) = LinearMap.ker (T ^ (j + 1)) := ⟨n, h_eq_n⟩
  let m := Nat.find h_exists
  have hm_eq : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1)) := Nat.find_spec h_exists
  have hm_le : m ≤ n := Nat.find_min' h_exists h_eq_n
  have hm_min : ∀ j : ℕ, j < m → LinearMap.ker (T ^ j) ≠ LinearMap.ker (T ^ (j + 1)) := by
    intro j hj
    exact Nat.find_min h_exists hj
  have hm_stab : ∀ k : ℕ, m ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m) :=
    ker_pow_stabilize_of_eq T m hm_eq
  exact ⟨⟨m, hm_le, hm_eq, hm_min, hm_stab⟩, h_part2⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `stabilization_of_null_spaces_at_dim` are jointly
satisfiable by a non-zero nilpotent shift operator on `Fin 2 → ℝ`.
-/
lemma stabilization_of_null_spaces_at_dim_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      T ≠ 0 ∧
      LinearMap.ker (T ^ 0) ≠ LinearMap.ker (T ^ 1) ∧
      LinearMap.ker (T ^ 2) = ⊤ := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 1, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · simp
  · intro h_zero
    have h_val : T ![0, 1] 0 = 0 := by
      have := congr_fun (LinearMap.congr_fun h_zero ![0, 1]) 0
      simpa using this
    simp [T] at h_val
  · intro h_eq
    have h_mem : ![1, 0] ∈ LinearMap.ker (T ^ 1) := by
      rw [LinearMap.mem_ker, pow_one]
      ext i
      fin_cases i <;> simp [T]
    rw [← h_eq, LinearMap.mem_ker, pow_zero] at h_mem
    have h_val := congr_fun h_mem 0
    simp at h_val
  · ext v
    rw [LinearMap.mem_ker]
    constructor
    · intro _
      trivial
    · intro _
      rw [sq, mul_apply_eq_comp]
      ext i
      fin_cases i <;> simp [T]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.stabilization_of_null_spaces_at_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stabilization_of_null_spaces_at_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.stabilization_of_null_spaces_at_dim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stabilization_of_null_spaces_at_dim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
