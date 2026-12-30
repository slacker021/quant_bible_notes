-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Proposition: Strict Inclusion Until Stabilization of Null Spaces
# Markdown Proof: [[Proof of Strict Inclusion Until Stabilization of Null Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024, Proposition 8.3
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any field `F` (which specializes directly to `ℝ` and `ℂ`) and any
  (not necessarily finite-dimensional) `F`-vector space `V`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the null spaces of consecutive powers of a linear operator form an
increasing chain: `ker (T ^ j) ≤ ker (T ^ (j + 1))`.
-/
private lemma ker_pow_le_succ
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (j : ℕ) :
    LinearMap.ker (T ^ j) ≤ LinearMap.ker (T ^ (j + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  calc
    (T ^ (j + 1)) v = (T * T ^ j) v := by rw [pow_succ']
    _ = T ((T ^ j) v) := rfl
    _ = T 0 := by rw [hv]
    _ = 0 := map_zero T

/--
Establishes the one-step propagation property: if `ker (T ^ j) = ker (T ^ (j + 1))`,
then `ker (T ^ (j + 1)) = ker (T ^ (j + 2))`.
-/
private lemma ker_pow_eq_succ_step
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (j : ℕ)
    (h_eq : LinearMap.ker (T ^ j) = LinearMap.ker (T ^ (j + 1))) :
    LinearMap.ker (T ^ (j + 1)) = LinearMap.ker (T ^ (j + 2)) := by
  apply le_antisymm
  · exact ker_pow_le_succ T (j + 1)
  · intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    -- Step 1: Rewrite T^(j+2) v = T^(j+1)(T v) = 0 to place T v ∈ ker (T^(j+1)).
    have h_tv_j1 : T v ∈ LinearMap.ker (T ^ (j + 1)) := by
      rw [LinearMap.mem_ker]
      calc
        (T ^ (j + 1)) (T v) = (T ^ (j + 1) * T) v := rfl
        _ = (T ^ (j + 2)) v := by rw [← pow_succ]
        _ = 0 := hv
    -- Step 2: Use the hypothesis ker (T^j) = ker (T^(j+1)) to obtain T v ∈ ker (T^j).
    have h_tv_j : T v ∈ LinearMap.ker (T ^ j) := by
      rw [h_eq]
      exact h_tv_j1
    -- Step 3: Conclude T^(j+1) v = T^j (T v) = 0.
    rw [LinearMap.mem_ker] at h_tv_j
    calc
      (T ^ (j + 1)) v = (T ^ j * T) v := by rw [pow_succ]
      _ = (T ^ j) (T v) := rfl
      _ = 0 := h_tv_j

-- Zone 5: Primary Target Theorems
/--
Establishes permanent stabilization of null spaces of operator powers:
if `ker (T ^ m) = ker (T ^ (m + 1))` for some `m : ℕ`, then
`ker (T ^ k) = ker (T ^ m)` for every `k ≥ m`.
-/
theorem null_space_stabilizes
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (m : ℕ)
    (h_stab : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1))) :
    ∀ k : ℕ, m ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m) := by
  intro k hk
  induction k with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hk
    subst hm
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with h_eq | h_lt
    · subst h_eq
      rfl
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp h_lt
      have h_prev : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m) := ih hmk
      -- Prove the consecutive equality ker (T^k) = ker (T^(k+1)) by induction from m.
      have h_pair : ∀ n : ℕ, m ≤ n →
          LinearMap.ker (T ^ n) = LinearMap.ker (T ^ (n + 1)) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact h_stab
        | succ r _ ihr => exact ker_pow_eq_succ_step T r ihr
      have h_step : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1)) := h_pair k hmk
      calc
        LinearMap.ker (T ^ (k + 1)) = LinearMap.ker (T ^ k) := h_step.symm
        _ = LinearMap.ker (T ^ m) := h_prev

/--
Establishes strict inclusion of null spaces prior to stabilization:
if `ker (T ^ k) ≠ ker (T ^ (k + 1))` for some `k ≥ 1`, then
`ker (T ^ 0) = ⊥`, `ker (T ^ j) < ker (T ^ (j + 1))` for every `j < k`,
and `ker (T ^ k) < ker (T ^ (k + 1))`.
-/
theorem strict_inclusion_until_stabilization
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (k : ℕ)
    (h_ne : LinearMap.ker (T ^ k) ≠ LinearMap.ker (T ^ (k + 1))) :
    LinearMap.ker (T ^ 0) = ⊥ ∧
    (∀ j : ℕ, j < k → LinearMap.ker (T ^ j) < LinearMap.ker (T ^ (j + 1))) ∧
    LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Base equality: ker (T ^ 0) = ker id = ⊥.
    rw [pow_zero]
    exact LinearMap.ker_id
  · -- Strict inclusion for every j < k.
    intro j hj
    have h_le : LinearMap.ker (T ^ j) ≤ LinearMap.ker (T ^ (j + 1)) :=
      ker_pow_le_succ T j
    have h_ne_j : LinearMap.ker (T ^ j) ≠ LinearMap.ker (T ^ (j + 1)) := by
      intro h_eq_j
      have h_stab_k : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ j) :=
        null_space_stabilizes T j h_eq_j k (le_of_lt hj)
      have h_stab_k1 : LinearMap.ker (T ^ (k + 1)) = LinearMap.ker (T ^ j) :=
        null_space_stabilizes T j h_eq_j (k + 1) (le_of_lt (Nat.lt_succ_of_lt hj))
      exact h_ne (h_stab_k.trans h_stab_k1.symm)
    exact lt_of_le_of_ne h_le h_ne_j
  · -- Strict inclusion at k.
    exact lt_of_le_of_ne (ker_pow_le_succ T k) h_ne

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Constructs the explicit witness operator `T(x₀, x₁, x₂) = (x₁, 0, x₂)` on `Fin 3 → ℝ`,
which satisfies stabilization at `m = 2` and pre-stabilization strictness at `k = 1`,
with `T ≠ 0`.
-/
lemma strict_inclusion_until_stabilization_witness :
    ∃ (T : Module.End ℝ (Fin 3 → ℝ)),
      T ≠ 0 ∧
      LinearMap.ker (T ^ 2) = LinearMap.ker (T ^ 3) ∧
      LinearMap.ker (T ^ 1) ≠ LinearMap.ker (T ^ 2) := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x i =>
        match i with
        | ⟨0, _⟩ => x 1
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => x 2
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_, ?_⟩
  · -- Non-degeneracy: T ≠ 0 since T (0, 0, 1) has coordinate 2 equal to 1.
    intro hT
    let e2 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
    have hval := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 3 → ℝ) => f e2) hT) 2
    simp [T, e2] at hval
  · -- Stabilization at m = 2: ker (T^2) = ker (T^3).
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      calc
        (T ^ 3) x = T ((T ^ 2) x) := by rw [pow_succ'] ; rfl
        _ = T 0 := by rw [h]
        _ = 0 := map_zero T
    · intro h
      ext i
      have h2 := congr_fun h 2
      simp [T, pow_succ] at h2
      fin_cases i <;> simp [T, pow_succ, h2]
  · -- Strictness at k = 1: (0, 1, 0) ∈ ker (T^2) \ ker (T^1).
    intro h_eq
    let e1 : Fin 3 → ℝ := fun i => if i = 1 then 1 else 0
    have h_in_2 : e1 ∈ LinearMap.ker (T ^ 2) := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [T, pow_succ, e1]
    have h_in_1 : e1 ∈ LinearMap.ker (T ^ 1) := by
      rw [h_eq]
      exact h_in_2
    rw [LinearMap.mem_ker] at h_in_1
    have h0 := congr_fun h_in_1 0
    simp [T, e1] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.null_space_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_stabilizes

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.strict_inclusion_until_stabilization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_inclusion_until_stabilization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.strict_inclusion_until_stabilization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_inclusion_until_stabilization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
