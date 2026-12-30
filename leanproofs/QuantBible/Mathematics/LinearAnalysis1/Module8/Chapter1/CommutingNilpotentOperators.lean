-- Zone 1: Targeted Imports
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces - Chapter 1
# Target: Commuting Nilpotent Operators Form a Subspace Closed Under Products
# Markdown Proof: [[Proof of Commuting Nilpotent Operators Form a Subspace Closed Under Products]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8.
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized to an arbitrary `Field F`, and the vector space is an
  arbitrary `AddCommGroup V` with `[Module F V]` (no finite-dimensionality assumption).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
Part 1 (1): Scalar multiplication preserves nilpotency of a linear operator.
If `M ^ m = 0` with `1 ≤ m`, then `(c • M) ^ m = 0`, and if `c ≠ 0` then
`(c • M) ^ k = 0 ↔ M ^ k = 0` for every `k : ℕ`.
-/
theorem commuting_nilpotent_smul
    (M : Module.End F V)
    (c : F)
    (m : ℕ)
    (h_pow : M ^ m = 0) :
    (c • M) ^ m = 0 ∧ (c ≠ 0 → ∀ k : ℕ, (c • M) ^ k = 0 ↔ M ^ k = 0) := by
  constructor
  · calc
      (c • M) ^ m = c ^ m • M ^ m := smul_pow c M m
      _ = c ^ m • (0 : Module.End F V) := by rw [h_pow]
      _ = 0 := smul_zero (c ^ m)
  · intro hc k
    rw [smul_pow]
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc
    constructor
    · intro h
      have h_inv : (c ^ k)⁻¹ • (c ^ k • M ^ k) = (c ^ k)⁻¹ • (0 : Module.End F V) :=
        congrArg (fun T => (c ^ k)⁻¹ • T) h
      simpa [smul_smul, hck] using h_inv
    · intro h
      rw [h, smul_zero]

/--
Part 1 (2): The product of two commuting nilpotent operators with `M ^ m = 0`
and `N ^ r = 0` satisfies `(M * N) ^ min m r = 0`, hence is nilpotent.
-/
theorem commuting_nilpotent_mul
    (M N : Module.End F V)
    (m r : ℕ)
    (h_comm : M * N = N * M)
    (h_m : M ^ m = 0)
    (h_r : N ^ r = 0) :
    (M * N) ^ min m r = 0 ∧ IsNilpotent (M * N) := by
  have hc : Commute M N := h_comm
  have h_min : (M * N) ^ min m r = 0 := by
    rw [hc.mul_pow]
    by_cases hle : m ≤ r
    · rw [min_eq_left hle, h_m, zero_mul]
    · have hlt : r ≤ m := le_of_not_ge hle
      rw [min_eq_right hlt, h_r, mul_zero]
  exact ⟨h_min, ⟨min m r, h_min⟩⟩

/--
Part 1 (3): The sum of two commuting nilpotent operators with `M ^ m = 0` (`1 ≤ m`)
and `N ^ r = 0` (`1 ≤ r`) satisfies `(M + N) ^ (m + r - 1) = 0`, hence is nilpotent.
-/
theorem commuting_nilpotent_add
    (M N : Module.End F V)
    (m r : ℕ)
    (h_comm : M * N = N * M)
    (h_m_pos : 1 ≤ m)
    (h_r_pos : 1 ≤ r)
    (h_m : M ^ m = 0)
    (h_r : N ^ r = 0) :
    (M + N) ^ (m + r - 1) = 0 ∧ IsNilpotent (M + N) := by
  have hc : Commute M N := h_comm
  have h_sum : (M + N) ^ (m + r - 1) = 0 := by
    have _ : 1 ≤ m ∧ 1 ≤ r := ⟨h_m_pos, h_r_pos⟩
    rw [hc.add_pow]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_le : j ≤ m + r - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjm : m ≤ j
    · have hMj : M ^ j = 0 := pow_eq_zero_of_le hjm h_m
      rw [hMj, zero_mul, zero_mul]
    · have h_rem : r ≤ m + r - 1 - j := by omega
      have hNr : N ^ (m + r - 1 - j) = 0 := pow_eq_zero_of_le h_rem h_r
      rw [hNr, mul_zero, zero_mul]
  exact ⟨h_sum, ⟨m + r - 1, h_sum⟩⟩

end Part1

section Part2

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/--
Part 2: Given any commutative subalgebra `𝒜` of `Module.End F V`, the set of
nilpotent operators in `𝒜` forms a subspace of `Module.End F V` that is closed
under operator products.
-/
theorem commuting_nilpotent_subspace_and_mul_closed
    (𝒜 : Subalgebra F (Module.End F V))
    (h_comm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A * B = B * A) :
    ∃ (𝒩 : Submodule F (Module.End F V)),
      (∀ A, A ∈ 𝒩 ↔ A ∈ 𝒜 ∧ IsNilpotent A) ∧
      (∀ A ∈ 𝒩, ∀ B ∈ 𝒩, A * B ∈ 𝒩) := by
  let 𝒩 : Submodule F (Module.End F V) :=
    { carrier := {A : Module.End F V | A ∈ 𝒜 ∧ IsNilpotent A}
      zero_mem' := ⟨𝒜.zero_mem, ⟨1, pow_one 0⟩⟩
      add_mem' := by
        intro A B hA hB
        refine ⟨𝒜.add_mem hA.1 hB.1, ?_⟩
        rcases hA.2 with ⟨m, hm⟩
        rcases hB.2 with ⟨r, hr⟩
        exact (commuting_nilpotent_add A B (m + 1) (r + 1)
          (h_comm A hA.1 B hB.1)
          (Nat.succ_pos m) (Nat.succ_pos r)
          (by rw [pow_succ, hm, zero_mul])
          (by rw [pow_succ, hr, zero_mul])).2
      smul_mem' := by
        intro c A hA
        refine ⟨𝒜.smul_mem hA.1 c, ?_⟩
        rcases hA.2 with ⟨m, hm⟩
        exact ⟨m, (commuting_nilpotent_smul A c m hm).1⟩ }
  refine ⟨𝒩, fun _ => Iff.rfl, ?_⟩
  intro A hA B hB
  refine ⟨𝒜.mul_mem hA.1 hB.1, ?_⟩
  rcases hA.2 with ⟨m, hm⟩
  rcases hB.2 with ⟨r, hr⟩
  exact (commuting_nilpotent_mul A B m r (h_comm A hA.1 B hB.1) hm hr).2

end Part2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Explicit shift operator `M(x₀, x₁, x₂) = (x₁, x₂, 0)` on `Fin 3 → ℂ`.
-/
private def shiftOp : Module.End ℂ (Fin 3 → ℂ) where
  toFun x i :=
    match i with
    | 0 => x 1
    | 1 => x 2
    | 2 => 0
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/--
Certifies that all premises of `commuting_nilpotent_subspace_and_mul_closed` are
jointly satisfiable on `V = Fin 3 → ℂ` with the commutative subalgebra
`𝒜 = Algebra.adjoin ℂ {shiftOp}`, where `shiftOp ^ 2 ≠ 0` and `shiftOp ^ 3 = 0`.
-/
lemma commuting_nilpotent_witness :
    ∃ (𝒜 : Subalgebra ℂ (Module.End ℂ (Fin 3 → ℂ)))
      (M N : Module.End ℂ (Fin 3 → ℂ)),
      (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A * B = B * A) ∧
      M ∈ 𝒜 ∧ N ∈ 𝒜 ∧
      M ^ 2 ≠ 0 ∧ M ^ 3 = 0 ∧
      N = M ^ 2 ∧ N ^ 2 = 0 ∧
      M * N = 0 := by
  let 𝒜 : Subalgebra ℂ (Module.End ℂ (Fin 3 → ℂ)) := Algebra.adjoin ℂ {shiftOp}
  have hM_mem : shiftOp ∈ 𝒜 := Algebra.subset_adjoin (Set.mem_singleton shiftOp)
  have h_comm : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A * B = B * A := by
    intro A hA B hB
    induction hA using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      induction hB using Algebra.adjoin_induction with
      | mem y hy =>
        simp only [Set.mem_singleton_iff] at hy
        subst hy
        rfl
      | algebraMap r =>
        exact (Algebra.commutes r shiftOp).symm
      | add y z _ _ hy hz =>
        rw [mul_add, add_mul, hy, hz]
      | mul y z _ _ hy hz =>
        rw [← mul_assoc, hy, mul_assoc, hz, ← mul_assoc]
    | algebraMap r =>
      exact Algebra.commutes r B
    | add x y _ _ hx hy =>
      rw [add_mul, mul_add, hx, hy]
    | mul x y _ _ hx hy =>
      rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hM2_ne : shiftOp ^ 2 ≠ 0 := by
    intro h
    have hval := congrArg (fun (T : Module.End ℂ (Fin 3 → ℂ)) => T ![0, 0, 1] 0) h
    simp [pow_two, shiftOp] at hval
  have hM3_eq : shiftOp ^ 3 = 0 := by
    ext x i
    fin_cases i <;> simp [pow_succ, shiftOp]
  have hN_pow : (shiftOp ^ 2) ^ 2 = 0 := by
    rw [← pow_mul]
    change shiftOp ^ (3 + 1) = 0
    rw [pow_succ, hM3_eq, zero_mul]
  have hMN : shiftOp * shiftOp ^ 2 = 0 := by
    rw [← pow_succ']
    exact hM3_eq
  exact ⟨𝒜, shiftOp, shiftOp ^ 2, h_comm, hM_mem, 𝒜.pow_mem hM_mem 2,
    hM2_ne, hM3_eq, rfl, hN_pow, hMN⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.commuting_nilpotent_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_smul

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.commuting_nilpotent_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_mul

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.commuting_nilpotent_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_add

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.commuting_nilpotent_subspace_and_mul_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_subspace_and_mul_closed

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.commuting_nilpotent_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commuting_nilpotent_witness

end QuantBible.LinearAnalysis1.Module8.Chapter1
