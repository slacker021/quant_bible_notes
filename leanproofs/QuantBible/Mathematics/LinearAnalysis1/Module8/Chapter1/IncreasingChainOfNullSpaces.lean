-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics
# Chapter: Linear Analysis 1 - Module 8 - Chapter 1
# Target: Proposition: Increasing Chain of Null Spaces of Operator Powers
# Markdown Proof: [[Proof of Increasing Chain of Null Spaces of Operator Powers]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Prop. 8.3
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from F in {R, C} to an arbitrary field F.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any linear operator `T` on a vector space `V` over a field `F`,
the null spaces of the operator powers `T^k` form an increasing chain of `T`-invariant
subspaces starting at the zero subspace:
`⊥ = ker (T^0)`, `ker (T^k) ≤ ker (T^(k+1))`, and `T(v) ∈ ker (T^k)` for all `v ∈ ker (T^k)`.
-/
theorem increasing_chain_of_null_spaces
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) :
    LinearMap.ker (T ^ 0) = ⊥ ∧
    (∀ k : ℕ, LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1))) ∧
    (∀ k : ℕ, ∀ v ∈ LinearMap.ker (T ^ k), T v ∈ LinearMap.ker (T ^ k)) := by
  -- Milestone 1: Establish that the null space of T^0 is the zero subspace.
  have h_zero : LinearMap.ker (T ^ 0) = ⊥ := by
    rw [pow_zero]
    exact LinearMap.ker_id
  -- Milestone 2: Establish the nested inclusion ker (T^k) ≤ ker (T^(k+1)).
  have h_inc : ∀ k : ℕ, LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1)) := by
    intro k v hv
    rw [LinearMap.mem_ker] at hv ⊢
    calc
      (T ^ (k + 1)) v = (T * T ^ k) v := by rw [pow_succ']
      _ = T ((T ^ k) v) := rfl
      _ = T 0 := by rw [hv]
      _ = 0 := map_zero T
  -- Milestone 3: Establish T-invariance of ker (T^k) for every k : ℕ.
  have h_inv : ∀ k : ℕ, ∀ v ∈ LinearMap.ker (T ^ k), T v ∈ LinearMap.ker (T ^ k) := by
    intro k v hv
    rw [LinearMap.mem_ker]
    have hv_next : (T ^ (k + 1)) v = 0 := by
      exact LinearMap.mem_ker.mp (h_inc k hv)
    calc
      (T ^ k) (T v) = (T ^ k * T) v := rfl
      _ = (T ^ (k + 1)) v := by rw [← pow_succ]
      _ = 0 := hv_next
  exact ⟨h_zero, h_inc, h_inv⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `increasing_chain_of_null_spaces` are satisfied
by an explicit non-degenerate nilpotent operator `T(x₀, x₁) = (x₁, 0)` on `ℝ²`,
whose null spaces strictly increase at steps 0, 1, and 2.
-/
lemma increasing_chain_of_null_spaces_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)),
      LinearMap.ker (T ^ 0) = ⊥ ∧
      LinearMap.ker (T ^ 0) < LinearMap.ker (T ^ 1) ∧
      LinearMap.ker (T ^ 1) < LinearMap.ker (T ^ 2) := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 1 else 0
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by
        intro r x
        ext i
        by_cases hi : i = 0 <;> simp [hi] }
  have h_main := increasing_chain_of_null_spaces T
  refine ⟨T, h_main.1, ?_, ?_⟩
  · -- Strict inclusion ker (T^0) < ker (T^1), witnessed by (1, 0).
    refine lt_of_le_of_ne (h_main.2.1 0) ?_
    intro h_eq
    let v0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have h_in : v0 ∈ LinearMap.ker (T ^ 1) := by
      rw [pow_one, LinearMap.mem_ker]
      ext i
      by_cases hi : i = 0 <;> simp [T, v0, hi]
    have h_in0 : v0 ∈ LinearMap.ker (T ^ 0) := h_eq ▸ h_in
    rw [h_main.1, Submodule.mem_bot] at h_in0
    have h10 : (1 : ℝ) = 0 := by simpa [v0] using congr_fun h_in0 0
    norm_num at h10
  · -- Strict inclusion ker (T^1) < ker (T^2), witnessed by (0, 1).
    refine lt_of_le_of_ne (h_main.2.1 1) ?_
    intro h_eq
    let v1 : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
    have h_in : v1 ∈ LinearMap.ker (T ^ 2) := by
      rw [LinearMap.mem_ker]
      ext i
      by_cases hi : i = 0 <;> simp [T, v1, pow_two, hi]
    have h_in1 : v1 ∈ LinearMap.ker (T ^ 1) := h_eq ▸ h_in
    rw [pow_one, LinearMap.mem_ker] at h_in1
    have h10 : (1 : ℝ) = 0 := by simpa [T, v1] using congr_fun h_in1 0
    norm_num at h10

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.increasing_chain_of_null_spaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms increasing_chain_of_null_spaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.increasing_chain_of_null_spaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms increasing_chain_of_null_spaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
