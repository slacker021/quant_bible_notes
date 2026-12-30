-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space
# Markdown Proof: [[Proof of Fitting Direct-Sum Decomposition of a Finite-Dimensional Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 8.A,
  ISBN 978-3-031-41025-3
# Signature Fidelity Note: The Markdown statement quantifies over `𝔽 ∈ {ℝ, ℂ}`.
  The Lean theorem is stated more generally over any field `𝕜` with `[Field 𝕜]`,
  which specializes directly to both `ℝ` and `ℂ`. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that stabilization of the kernel chain at exponent `m` persists
for every exponent `k ≥ m`.
-/
private lemma ker_pow_eq_of_stabilize
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (T : Module.End 𝕜 V)
    (m : ℕ)
    (h_stab : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1))) :
    ∀ k, m ≤ k → LinearMap.ker (T ^ k) = LinearMap.ker (T ^ m) := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simp
  | succ d ih =>
    apply le_antisymm
    · intro v hv
      have h_pow : T ^ (m + d + 1) = T ^ (m + 1) * T ^ d := by
        rw [← pow_add]
        congr 1
        omega
      have h_in_mp1 : (T ^ d) v ∈ LinearMap.ker (T ^ (m + 1)) := by
        rw [LinearMap.mem_ker]
        have h_eq : (T ^ (m + 1)) ((T ^ d) v) = (T ^ (m + d + 1)) v := by
          rw [h_pow]
          rfl
        rw [h_eq]
        exact LinearMap.mem_ker.mp hv
      rw [← h_stab] at h_in_mp1
      have h_in_md : v ∈ LinearMap.ker (T ^ (m + d)) := by
        rw [LinearMap.mem_ker]
        have h_pow' : T ^ (m + d) = T ^ m * T ^ d := pow_add T m d
        rw [h_pow']
        exact LinearMap.mem_ker.mp h_in_mp1
      exact ih (by omega) ▸ h_in_md
    · intro v hv
      have h_in_md : v ∈ LinearMap.ker (T ^ (m + d)) := (ih (by omega)) ▸ hv
      rw [LinearMap.mem_ker] at h_in_md ⊢
      have h_pow : T ^ (m + (d + 1)) = T * T ^ (m + d) := by
        rw [show m + (d + 1) = 1 + (m + d) by omega, pow_add, pow_one]
      rw [h_pow, mul_apply_eq_comp, h_in_md, map_zero]

/--
Establishes that on a finite-dimensional vector space, the kernel chain of
powers of any linear operator stabilizes at `Module.finrank 𝕜 V`.
-/
private lemma ker_pow_finrank_eq_succ
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : Module.End 𝕜 V) :
    LinearMap.ker (T ^ Module.finrank 𝕜 V) =
      LinearMap.ker (T ^ (Module.finrank 𝕜 V + 1)) := by
  by_contra h_ne
  have h_strict : ∀ k ≤ Module.finrank 𝕜 V,
      LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) := by
    intro k hk
    have h_le : LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1)) := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
    refine lt_of_le_of_ne h_le ?_
    intro h_eq
    have h_stab := ker_pow_eq_of_stabilize T k h_eq
    have h1 := h_stab (Module.finrank 𝕜 V) hk
    have h2 := h_stab (Module.finrank 𝕜 V + 1) (by omega)
    exact h_ne (h1.trans h2.symm)
  have h_bound : ∀ k ≤ Module.finrank 𝕜 V + 1,
      k ≤ Module.finrank 𝕜 (LinearMap.ker (T ^ k)) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h_prev : k ≤ Module.finrank 𝕜 (LinearMap.ker (T ^ k)) := ih (by omega)
      have h_lt : Module.finrank 𝕜 (LinearMap.ker (T ^ k)) <
          Module.finrank 𝕜 (LinearMap.ker (T ^ (k + 1))) :=
        Submodule.finrank_lt_finrank_of_lt (h_strict k (by omega))
      omega
  have h_top : Module.finrank 𝕜 V + 1 ≤
      Module.finrank 𝕜 (LinearMap.ker (T ^ (Module.finrank 𝕜 V + 1))) :=
    h_bound (Module.finrank 𝕜 V + 1) le_rfl
  have h_le_dim : Module.finrank 𝕜 (LinearMap.ker (T ^ (Module.finrank 𝕜 V + 1))) ≤
      Module.finrank 𝕜 V :=
    Submodule.finrank_le _
  omega

/--
Establishes that powers of a restricted operator agree with the restriction
of the corresponding power of the ambient operator.
-/
private lemma restrict_pow_apply
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (T : Module.End 𝕜 V)
    (U : Submodule 𝕜 V)
    (h_inv : ∀ v ∈ U, T v ∈ U)
    (k : ℕ)
    (v : U) :
    (((T.restrict h_inv) ^ k) v : V) = (T ^ k) (v : V) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    calc
      (((T.restrict h_inv) ^ (k + 1)) v : V)
          = (T.restrict h_inv (((T.restrict h_inv) ^ k) v) : V) := by
            rw [pow_succ', mul_apply_eq_comp]
      _ = T ((((T.restrict h_inv) ^ k) v : V)) := rfl
      _ = T ((T ^ k) (v : V)) := by rw [ih]
      _ = (T ^ (k + 1)) (v : V) := by
            rw [pow_succ', mul_apply_eq_comp]

-- Zone 5: Primary Target Theorem
/--
Establishes the Fitting direct-sum decomposition of a finite-dimensional vector
space `V` for any linear operator `T` and stabilization exponent `m ≤ finrank 𝕜 V`:
1. `ker (T ^ n)` and `range (T ^ n)` are complementary subspaces
   (`V = ker (T ^ n) ⊕ range (T ^ n)`).
2. `ker (T ^ n) = ker (T ^ m)` and `range (T ^ n) = range (T ^ m)`.
3. Both `ker (T ^ n)` and `range (T ^ n)` are `T`-invariant.
4. The restriction of `T` to `ker (T ^ n)` is nilpotent, annihilated by both `m` and `n`.
5. The restriction of `T` to `range (T ^ n)` is bijective (invertible).
-/
theorem fitting_direct_sum_decomposition
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : Module.End 𝕜 V)
    (m : ℕ)
    (h_m_le : m ≤ Module.finrank 𝕜 V)
    (h_stab : LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1))) :
    let n := Module.finrank 𝕜 V
    let U := LinearMap.ker (T ^ n)
    let W := LinearMap.range (T ^ n)
    IsCompl U W ∧
    U = LinearMap.ker (T ^ m) ∧
    W = LinearMap.range (T ^ m) ∧
    IsCompl (LinearMap.ker (T ^ m)) (LinearMap.range (T ^ m)) ∧
    ∃ (hU_inv : ∀ v ∈ U, T v ∈ U) (hW_inv : ∀ w ∈ W, T w ∈ W),
      (T.restrict hU_inv) ^ m = 0 ∧
      (T.restrict hU_inv) ^ n = 0 ∧
      IsNilpotent (T.restrict hU_inv) ∧
      Function.Bijective (T.restrict hW_inv) := by
  intro n U W
  -- Part 1, Milestone 1: Stabilization at `n` gives `ker (T ^ (2 * n)) = ker (T ^ n)`.
  have h_stab_n : LinearMap.ker (T ^ n) = LinearMap.ker (T ^ (n + 1)) :=
    ker_pow_finrank_eq_succ T
  have h_ker_2n : LinearMap.ker (T ^ (2 * n)) = LinearMap.ker (T ^ n) :=
    ker_pow_eq_of_stabilize T n h_stab_n (2 * n) (by omega)
  -- Part 1, Milestone 2: Disjointness `U ⊓ W = ⊥`.
  have h_disj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro v hvU hvW
    obtain ⟨u, rfl⟩ := hvW
    have h_u_2n : u ∈ LinearMap.ker (T ^ (2 * n)) := by
      rw [LinearMap.mem_ker]
      have h_pow : T ^ (2 * n) = T ^ n * T ^ n := by
        rw [← pow_add, two_mul]
      rw [h_pow, mul_apply_eq_comp]
      exact LinearMap.mem_ker.mp hvU
    rw [h_ker_2n] at h_u_2n
    exact LinearMap.mem_ker.mp h_u_2n
  -- Part 1, Milestone 3: Spanning `U ⊔ W = ⊤` via rank-nullity and dimension formula.
  have h_codisj : Codisjoint U W := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h_dim_sum : Module.finrank 𝕜 (U ⊔ W : Submodule 𝕜 V) +
        Module.finrank 𝕜 (U ⊓ W : Submodule 𝕜 V) =
        Module.finrank 𝕜 U + Module.finrank 𝕜 W :=
      Submodule.finrank_sup_add_finrank_inf_eq U W
    have h_inf_bot : (U ⊓ W : Submodule 𝕜 V) = ⊥ := h_disj.eq_bot
    have h_finrank_inf : Module.finrank 𝕜 (U ⊓ W : Submodule 𝕜 V) = 0 := by
      rw [h_inf_bot, finrank_bot]
    have h_rn : Module.finrank 𝕜 W + Module.finrank 𝕜 U = n :=
      LinearMap.finrank_range_add_finrank_ker (T ^ n)
    omega
  have h_compl_n : IsCompl U W := ⟨h_disj, h_codisj⟩
  -- Part 1, Milestone 4: Equality of `n`-th and `m`-th kernels and ranges.
  have h_ker_eq : U = LinearMap.ker (T ^ m) :=
    ker_pow_eq_of_stabilize T m h_stab n h_m_le
  have h_range_le : W ≤ LinearMap.range (T ^ m) := by
    intro w hw
    obtain ⟨x, rfl⟩ := hw
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h_m_le
    refine ⟨(T ^ d) x, ?_⟩
    change (T ^ m * T ^ d) x = (T ^ n) x
    rw [← pow_add, ← hd]
  have h_range_eq : W = LinearMap.range (T ^ m) := by
    apply Submodule.eq_of_le_of_finrank_eq h_range_le
    have h_rn_n : Module.finrank 𝕜 W + Module.finrank 𝕜 U = n :=
      LinearMap.finrank_range_add_finrank_ker (T ^ n)
    have h_rn_m : Module.finrank 𝕜 (LinearMap.range (T ^ m)) +
        Module.finrank 𝕜 (LinearMap.ker (T ^ m)) = n :=
      LinearMap.finrank_range_add_finrank_ker (T ^ m)
    rw [← h_ker_eq] at h_rn_m
    omega
  have h_compl_m : IsCompl (LinearMap.ker (T ^ m)) (LinearMap.range (T ^ m)) := by
    rw [← h_ker_eq, ← h_range_eq]
    exact h_compl_n
  -- Part 2, Milestone 1: `T`-invariance of `U` and `W`.
  have hU_inv : ∀ v ∈ U, T v ∈ U := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h_comm : T ^ n * T = T * T ^ n := by
      rw [← pow_succ, pow_succ']
    calc
      (T ^ n) (T v) = (T ^ n * T) v := rfl
      _ = (T * T ^ n) v := by rw [h_comm]
      _ = T ((T ^ n) v) := rfl
      _ = T 0 := by rw [hv]
      _ = 0 := map_zero T
  have hW_inv : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    obtain ⟨x, rfl⟩ := hw
    refine ⟨T x, ?_⟩
    have h_comm : T ^ n * T = T * T ^ n := by
      rw [← pow_succ, pow_succ']
    change (T ^ n * T) x = (T * T ^ n) x
    rw [h_comm]
  -- Part 2, Milestone 2: Nilpotency of `T.restrict hU_inv`.
  have h_pow_m_zero : (T.restrict hU_inv) ^ m = 0 := by
    ext v
    change (((T.restrict hU_inv) ^ m) v : V) = 0
    rw [restrict_pow_apply T U hU_inv m v]
    have hv_m : (v : V) ∈ LinearMap.ker (T ^ m) := by
      rw [← h_ker_eq]
      exact v.property
    exact LinearMap.mem_ker.mp hv_m
  have h_pow_n_zero : (T.restrict hU_inv) ^ n = 0 := by
    ext v
    change (((T.restrict hU_inv) ^ n) v : V) = 0
    rw [restrict_pow_apply T U hU_inv n v]
    exact LinearMap.mem_ker.mp v.property
  have h_nilp : IsNilpotent (T.restrict hU_inv) := ⟨n, h_pow_n_zero⟩
  -- Part 2, Milestone 3: Bijectivity (invertibility) of `T.restrict hW_inv`.
  have h_surj : Function.Surjective (T.restrict hW_inv) := by
    intro w
    have h_ker_np1 : LinearMap.ker (T ^ (n + 1)) = LinearMap.ker (T ^ n) :=
      h_stab_n.symm
    have h_range_le_np1 : LinearMap.range (T ^ (n + 1)) ≤ W := by
      intro y hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨T x, by rw [pow_succ, mul_apply_eq_comp]⟩
    have h_range_eq_np1 : LinearMap.range (T ^ (n + 1)) = W := by
      apply Submodule.eq_of_le_of_finrank_eq h_range_le_np1
      have h_rn_n : Module.finrank 𝕜 W + Module.finrank 𝕜 (LinearMap.ker (T ^ n)) =
          Module.finrank 𝕜 V :=
        LinearMap.finrank_range_add_finrank_ker (T ^ n)
      have h_rn_np1 : Module.finrank 𝕜 (LinearMap.range (T ^ (n + 1))) +
          Module.finrank 𝕜 (LinearMap.ker (T ^ (n + 1))) = Module.finrank 𝕜 V :=
        LinearMap.finrank_range_add_finrank_ker (T ^ (n + 1))
      rw [h_ker_np1] at h_rn_np1
      omega
    have hw_np1 : (w : V) ∈ LinearMap.range (T ^ (n + 1)) := by
      rw [h_range_eq_np1]
      exact w.property
    obtain ⟨x, hx⟩ := hw_np1
    refine ⟨⟨(T ^ n) x, ⟨x, rfl⟩⟩, ?_⟩
    ext
    change T ((T ^ n) x) = (w : V)
    rw [← hx, pow_succ', mul_apply_eq_comp]
  have h_bij : Function.Bijective (T.restrict hW_inv) := by
    refine ⟨?_, h_surj⟩
    exact (LinearMap.injective_iff_surjective (f := T.restrict hW_inv)).mpr h_surj
  exact ⟨h_compl_n, h_ker_eq, h_range_eq, h_compl_m,
    hU_inv, hW_inv, h_pow_m_zero, h_pow_n_zero, h_nilp, h_bij⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `fitting_direct_sum_decomposition` are jointly
satisfiable by the non-degenerate operator `T(x₁, x₂, x₃) = (x₂, 0, x₃)` on `ℝ³`
with `m = 2 < 3 = finrank ℝ (Fin 3 → ℝ)`.
-/
lemma fitting_direct_sum_decomposition_witness :
    ∃ (T : Module.End ℝ (Fin 3 → ℝ)) (m : ℕ),
      m ≤ Module.finrank ℝ (Fin 3 → ℝ) ∧
      LinearMap.ker (T ^ m) = LinearMap.ker (T ^ (m + 1)) ∧
      T ≠ 0 ∧
      T ^ 2 ≠ T := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x i => match i with
        | 0 => x 1
        | 1 => 0
        | 2 => x 2
      map_add' := fun x y => by
        funext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        funext i
        fin_cases i <;> simp }
  refine ⟨T, 2, ?_, ?_, ?_, ?_⟩
  · simp
  · ext v
    constructor
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [pow_succ', mul_apply_eq_comp, hv, map_zero]
    · intro hv
      rw [LinearMap.mem_ker] at hv ⊢
      funext i
      have hi := congrFun hv i
      fin_cases i
      · simp [T, pow_succ, mul_apply_eq_comp] at hi ⊢
      · simp [T, pow_succ, mul_apply_eq_comp] at hi ⊢
      · simp only [Fin.reduceFinMk, Fin.isValue, Pi.zero_apply] at hi ⊢
        exact hi
  · intro h_zero
    have h := congrFun (LinearMap.congr_fun h_zero ![0, 0, 1]) 2
    norm_num [T] at h
  · intro h_idem
    have h := congrFun (LinearMap.congr_fun h_idem ![0, 1, 0]) 0
    norm_num [T, pow_succ, mul_apply_eq_comp] at h

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.fitting_direct_sum_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fitting_direct_sum_decomposition

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.fitting_direct_sum_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fitting_direct_sum_decomposition_witness

end QuantBible.LinearAnalysis1.Module8.Chapter1
