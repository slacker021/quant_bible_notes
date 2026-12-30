-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Dimension Bound on Nilpotency Index
# Markdown Proof: [[Proof of Dimension Bound on Nilpotency Index]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024,
  Proposition 8.18 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any scalar field `F`. Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes monotonicity of the null-space chain of powers of an endomorphism.
-/
private lemma ker_pow_mono
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    (T : Module.End F V)
    {j k : ℕ}
    (hjk : j ≤ k) :
    LinearMap.ker (T ^ j) ≤ LinearMap.ker (T ^ k) := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    intro v hv
    have h_m : (T ^ m) v = 0 := ih hv
    rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp, h_m, map_zero]

/--
Shows that once two consecutive null spaces of powers of an endomorphism agree,
every subsequent null space coincides with them.
-/
private lemma ker_pow_eq_of_step
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    (T : Module.End F V)
    {k : ℕ}
    (h_eq : LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1))) :
    ∀ j : ℕ, k ≤ j → LinearMap.ker (T ^ j) = LinearMap.ker (T ^ k) := by
  intro j hkj
  induction hkj with
  | refl => rfl
  | @step m hkm ih =>
    apply le_antisymm
    · intro v hv
      have h_pow : (T ^ (m + 1)) v = 0 := hv
      rw [pow_succ, mul_apply_eq_comp] at h_pow
      have h_Tv_ker_m : T v ∈ LinearMap.ker (T ^ m) := by
        simpa [LinearMap.mem_ker] using h_pow
      have h_Tv_ker_k : T v ∈ LinearMap.ker (T ^ k) := by
        rw [← ih]
        exact h_Tv_ker_m
      have h_v_ker_k1 : v ∈ LinearMap.ker (T ^ (k + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp]
        exact h_Tv_ker_k
      rw [← h_eq] at h_v_ker_k1
      exact h_v_ker_k1
    · exact ker_pow_mono T (Nat.le_succ_of_le hkm)

/--
Shows that on a finite-dimensional vector space of dimension `n`, the null-space
chain of powers of any endomorphism stabilizes no later than index `n`.
-/
private lemma ker_pow_eq_ker_pow_finrank
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (T : Module.End F V)
    {j : ℕ}
    (hj : Module.finrank F V ≤ j) :
    LinearMap.ker (T ^ j) = LinearMap.ker (T ^ Module.finrank F V) := by
  classical
  set n := Module.finrank F V
  -- If two consecutive kernels agree at some k ≤ n, the chain is constant from k onward.
  suffices ∃ k ≤ n, LinearMap.ker (T ^ k) = LinearMap.ker (T ^ (k + 1)) by
    rcases this with ⟨k, hkn, h_eq⟩
    have h_j : LinearMap.ker (T ^ j) = LinearMap.ker (T ^ k) :=
      ker_pow_eq_of_step T h_eq j (le_trans hkn hj)
    have h_n : LinearMap.ker (T ^ n) = LinearMap.ker (T ^ k) :=
      ker_pow_eq_of_step T h_eq n hkn
    rw [h_j, h_n]
  by_contra h_none
  push Not at h_none
  have h_strict : ∀ k ≤ n, LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1)) := by
    intro k hkn
    exact lt_of_le_of_ne (ker_pow_mono T (Nat.le_succ k)) (h_none k hkn)
  have h_dim : ∀ k ≤ n + 1, k ≤ Module.finrank F (LinearMap.ker (T ^ k)) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hr : r ≤ n := Nat.lt_succ_iff.mp hk
      have h_lt : Module.finrank F (LinearMap.ker (T ^ r)) <
          Module.finrank F (LinearMap.ker (T ^ (r + 1))) :=
        Submodule.finrank_lt_finrank_of_lt (h_strict r hr)
      have h_r : r ≤ Module.finrank F (LinearMap.ker (T ^ r)) := ih (Nat.le_of_lt hk)
      omega
  have h_bound : Module.finrank F (LinearMap.ker (T ^ (n + 1))) ≤ n :=
    Submodule.finrank_le (LinearMap.ker (T ^ (n + 1)))
  have h_contra : n + 1 ≤ n := le_trans (h_dim (n + 1) le_rfl) h_bound
  omega

-- Zone 5: Primary Target Theorem
/--
Part 1: For any nilpotent operator `N` on a finite-dimensional vector space `V`
of dimension `n = Module.finrank F V`, the `n`-th power `N ^ n` is the zero operator.
-/
theorem nilpotent_pow_finrank_eq_zero
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (N : Module.End F V)
    (h_nilp : IsNilpotent N) :
    N ^ Module.finrank F V = 0 := by
  set n := Module.finrank F V
  rcases h_nilp with ⟨m, hm⟩
  -- Milestone 1: Every vector lies in ker (N ^ m), hence in ker (N ^ max m n).
  have h_ker_m : LinearMap.ker (N ^ m) = ⊤ := by
    ext v
    simp [hm]
  set j := max m n
  have h_ker_j : LinearMap.ker (N ^ j) = ⊤ := by
    apply top_unique
    rw [← h_ker_m]
    exact ker_pow_mono N (le_max_left m n)
  -- Milestone 2: Stabilization at dimension n yields ker (N ^ n) = ker (N ^ j) = ⊤.
  have h_ker_n : LinearMap.ker (N ^ n) = ⊤ := by
    rw [← ker_pow_eq_ker_pow_finrank N (le_max_right m n)]
    exact h_ker_j
  ext v
  have hv : v ∈ LinearMap.ker (N ^ n) := by
    rw [h_ker_n]
    trivial
  simpa [LinearMap.mem_ker] using hv

/--
Part 2: On a positive-dimensional finite-dimensional vector space `V` of dimension `n ≥ 1`,
every nilpotent operator `N` admits a unique index `m` with `1 ≤ m ≤ n` such that the
null-space chain strictly increases before `m` and equals `⊤` from `m` onward.
-/
theorem dimension_bound_on_nilpotency_index
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (N : Module.End F V)
    (h_dim_pos : 0 < Module.finrank F V)
    (h_nilp : IsNilpotent N) :
    ∃! m : ℕ,
      1 ≤ m ∧
      m ≤ Module.finrank F V ∧
      (∀ k : ℕ, k < m → LinearMap.ker (N ^ k) < LinearMap.ker (N ^ (k + 1))) ∧
      (∀ k : ℕ, m ≤ k → LinearMap.ker (N ^ k) = ⊤) := by
  classical
  set n := Module.finrank F V
  -- Milestone 1: By Part 1, n is a positive integer with N ^ n = 0.
  have h_Nn : N ^ n = 0 := nilpotent_pow_finrank_eq_zero N h_nilp
  have h_exists : ∃ k : ℕ, N ^ k = 0 := ⟨n, h_Nn⟩
  set m := Nat.find h_exists
  have hm_zero : N ^ m = 0 := Nat.find_spec h_exists
  have hm_le_n : m ≤ n := Nat.find_min' h_exists h_Nn
  -- Milestone 2: Positive dimension rules out m = 0 since N ^ 0 = 1 ≠ 0.
  have hm_ge_one : 1 ≤ m := by
    by_contra h_not
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hm_zero
    have h_sub : Subsingleton V := by
      refine ⟨fun x y => ?_⟩
      have hx : x = 0 := by
        have := congrArg (fun f : Module.End F V => f x) hm_zero
        simpa using this
      have hy : y = 0 := by
        have := congrArg (fun f : Module.End F V => f y) hm_zero
        simpa using this
      rw [hx, hy]
    have h_zero_dim : Module.finrank F V = 0 := Module.finrank_zero_of_subsingleton
    omega
  -- Milestone 3: Permanent equality at ⊤ from index m onward.
  have h_ker_m_top : LinearMap.ker (N ^ m) = ⊤ := by
    ext v
    simp [hm_zero]
  have h_top_after : ∀ k : ℕ, m ≤ k → LinearMap.ker (N ^ k) = ⊤ := by
    intro k hmk
    apply top_unique
    rw [← h_ker_m_top]
    exact ker_pow_mono N hmk
  -- Milestone 4: Strict inclusion for every index k < m.
  have h_strict_before :
      ∀ k : ℕ, k < m → LinearMap.ker (N ^ k) < LinearMap.ker (N ^ (k + 1)) := by
    intro k hkm
    apply lt_of_le_of_ne (ker_pow_mono N (Nat.le_succ k))
    intro h_eq
    have h_const : LinearMap.ker (N ^ m) = LinearMap.ker (N ^ k) :=
      ker_pow_eq_of_step N h_eq m (Nat.le_of_lt hkm)
    have h_ker_k_top : LinearMap.ker (N ^ k) = ⊤ := by
      rw [← h_const]
      exact h_ker_m_top
    have h_Nk_zero : N ^ k = 0 := by
      ext v
      have hv : v ∈ LinearMap.ker (N ^ k) := by
        rw [h_ker_k_top]
        trivial
      simpa [LinearMap.mem_ker] using hv
    exact Nat.find_min h_exists hkm h_Nk_zero
  -- Milestone 5: Uniqueness of the stabilization index m.
  refine ⟨m, ⟨hm_ge_one, hm_le_n, h_strict_before, h_top_after⟩, ?_⟩
  intro m' hm'
  rcases hm' with ⟨_, _, h_strict', h_top'⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · have h_lt_ker : LinearMap.ker (N ^ m') < LinearMap.ker (N ^ (m' + 1)) :=
      h_strict_before m' h_lt
    have h_eq1 : LinearMap.ker (N ^ m') = ⊤ := h_top' m' le_rfl
    have h_eq2 : LinearMap.ker (N ^ (m' + 1)) = ⊤ := h_top' (m' + 1) (Nat.le_succ m')
    rw [h_eq1, h_eq2] at h_lt_ker
    exact lt_irrefl ⊤ h_lt_ker
  · have h_lt_ker : LinearMap.ker (N ^ m) < LinearMap.ker (N ^ (m + 1)) :=
      h_strict' m h_gt
    have h_eq1 : LinearMap.ker (N ^ m) = ⊤ := h_top_after m le_rfl
    have h_eq2 : LinearMap.ker (N ^ (m + 1)) = ⊤ := h_top_after (m + 1) (Nat.le_succ m)
    rw [h_eq1, h_eq2] at h_lt_ker
    exact lt_irrefl ⊤ h_lt_ker

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `dimension_bound_on_nilpotency_index` are jointly
satisfiable by the non-zero shift operator `N(x₀, x₁) = (x₁, 0)` on `Fin 2 → ℝ`,
which has dimension `2`, `N ≠ 0`, and nilpotency index `2`.
-/
lemma dimension_bound_on_nilpotency_index_witness :
    ∃ (N : Module.End ℝ (Fin 2 → ℝ)),
      0 < Module.finrank ℝ (Fin 2 → ℝ) ∧
      IsNilpotent N ∧
      N ≠ 0 ∧
      N ^ 2 = 0 := by
  let N : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · norm_num [Module.finrank_fin_fun]
  · refine ⟨2, ?_⟩
    ext v i
    fin_cases i <;> simp [N, pow_two]
  · intro h_zero
    have h := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1] 0) h_zero
    norm_num [N] at h
  · ext v i
    fin_cases i <;> simp [N, pow_two]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.nilpotent_pow_finrank_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilpotent_pow_finrank_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.dimension_bound_on_nilpotency_index' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_bound_on_nilpotency_index

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.dimension_bound_on_nilpotency_index_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_bound_on_nilpotency_index_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
