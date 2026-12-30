-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.SupIndep
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.IncreasingChainOfNullSpaces

/-!
# Volume: Mathematics
# Chapter: Linear Analysis 1 - Module 8 - Chapter 1
# Target: Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues
# Markdown Proof: [[Proof of Linear Independence of Generalized Eigenvectors for Distinct
  Eigenvalues]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 8.13 & Cor. 8.14
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from F in {R, C} to an arbitrary field F.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  and `[FiniteDimensional F V]` solely for the dimension inequality in Part 2.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the generalized eigenspace `G(μ, T)` of a linear operator `T` on `V`
corresponding to a scalar `μ : F` as the supremum of the increasing chain of
null spaces `ker ((T - μ I)^k)` for `k : ℕ`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
Definition 8.10 (DOI: 10.1007/978-3-031-41026-0).
-/
def genEigenspace
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (μ : F) : Submodule F V :=
  ⨆ k : ℕ, LinearMap.ker ((T - μ • (1 : Module.End F V)) ^ k)

/--
Verifies that membership in `genEigenspace T μ` is equivalent to being
annihilated by `(T - μ • 1)^k` for some positive integer `k ≥ 1`.
-/
lemma mem_genEigenspace_iff
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (μ : F) (v : V) :
    v ∈ genEigenspace T μ ↔
      ∃ k : ℕ, 1 ≤ k ∧ ((T - μ • (1 : Module.End F V)) ^ k) v = 0 := by
  let S : Module.End F V := T - μ • (1 : Module.End F V)
  have h_chain := increasing_chain_of_null_spaces S
  have h_mono : Monotone (fun k : ℕ => LinearMap.ker (S ^ k)) :=
    monotone_nat_of_le_succ h_chain.2.1
  constructor
  · intro hv
    have h_dir : Directed (· ≤ ·) (fun k : ℕ => LinearMap.ker (S ^ k)) :=
      h_mono.directed_le
    rw [genEigenspace, Submodule.mem_iSup_of_directed _ h_dir] at hv
    rcases hv with ⟨k, hk⟩
    refine ⟨max k 1, le_max_right k 1, ?_⟩
    exact LinearMap.mem_ker.mp (h_mono (le_max_left k 1) hk)
  · rintro ⟨k, _, hk⟩
    rw [genEigenspace]
    exact Submodule.mem_iSup_of_mem k (LinearMap.mem_ker.mpr hk)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that shifted operators `T - a • 1` and `T - b • 1` commute.
-/
private lemma shift_comm
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (a b : F) :
    Commute (T - a • (1 : Module.End F V)) (T - b • (1 : Module.End F V)) := by
  unfold Commute SemiconjBy
  ext v
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_sub, map_smul, smul_sub, smul_smul, mul_comm a b]
  abel

/--
Establishes that powers of shifted operators `T - a • 1` and `T - b • 1` commute.
-/
private lemma shift_pow_comm
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (a b : F) (p q : ℕ) :
    Commute ((T - a • (1 : Module.End F V)) ^ p) ((T - b • (1 : Module.End F V)) ^ q) :=
  (shift_comm T a b).pow_pow p q

/--
Establishes the action of `(T - b • 1)^d` on an eigenvector `w` of `T` with eigenvalue `a`.
-/
private lemma shift_pow_apply_eigenvector
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (a b : F) (w : V) (hw : T w = a • w) (d : ℕ) :
    ((T - b • (1 : Module.End F V)) ^ d) w = ((a - b) ^ d) • w := by
  induction d with
  | zero =>
    simp [pow_zero]
  | succ d ih =>
    calc
      ((T - b • (1 : Module.End F V)) ^ (d + 1)) w
          = (T - b • (1 : Module.End F V)) (((T - b • (1 : Module.End F V)) ^ d) w) := by
            rw [pow_succ']
            rfl
      _ = (T - b • (1 : Module.End F V)) (((a - b) ^ d) • w) := by rw [ih]
      _ = ((a - b) ^ d) • ((T - b • (1 : Module.End F V)) w) := map_smul _ _ _
      _ = ((a - b) ^ d) • ((a - b) • w) := by
            congr 1
            rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hw, sub_smul]
      _ = ((a - b) ^ (d + 1)) • w := by
            rw [smul_smul, pow_succ]

/--
Establishes that a finite product of commuting shifted operator powers acts on an
eigenvector `w` of `T` with eigenvalue `a` as multiplication by the corresponding
product of scalar powers.
-/
private lemma finset_prod_shift_pow_apply_eigenvector
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*}
    (T : Module.End F V) (a : F) (w : V) (hw : T w = a • w)
    (s : Finset ι) (μ : ι → F) (d : ι → ℕ) :
    (s.noncommProd (fun j => (T - μ j • (1 : Module.End F V)) ^ d j)
      (fun i _ j _ _ => shift_pow_comm T (μ i) (μ j) (d i) (d j))) w =
      (∏ j ∈ s, (a - μ j) ^ d j) • w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h_emp : (∅ : Finset ι).noncommProd (fun j => (T - μ j • (1 : Module.End F V)) ^ d j)
        (fun i _ j _ _ => shift_pow_comm T (μ i) (μ j) (d i) (d j)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [h_emp, Finset.prod_empty, one_smul, one_apply_eq_self]
  | @insert j s hj ih =>
    have h_ins := Finset.noncommProd_insert_of_notMem s j
      (fun i => (T - μ i • (1 : Module.End F V)) ^ d i)
      (fun i₁ _ i₂ _ _ => shift_pow_comm T (μ i₁) (μ i₂) (d i₁) (d i₂)) hj
    rw [h_ins, Finset.prod_insert hj]
    calc
      (((T - μ j • (1 : Module.End F V)) ^ d j) *
          s.noncommProd (fun i => (T - μ i • (1 : Module.End F V)) ^ d i) _) w
          = ((T - μ j • (1 : Module.End F V)) ^ d j)
              ((s.noncommProd (fun i => (T - μ i • (1 : Module.End F V)) ^ d i) _) w) := rfl
      _ = ((T - μ j • (1 : Module.End F V)) ^ d j) ((∏ i ∈ s, (a - μ i) ^ d i) • w) := by
            rw [ih]
      _ = (∏ i ∈ s, (a - μ i) ^ d i) • (((T - μ j • (1 : Module.End F V)) ^ d j) w) :=
            map_smul _ _ _
      _ = (∏ i ∈ s, (a - μ i) ^ d i) • (((a - μ j) ^ d j) • w) := by
            rw [shift_pow_apply_eigenvector T a (μ j) w hw (d j)]
      _ = ((a - μ j) ^ d j * ∏ i ∈ s, (a - μ i) ^ d i) • w := by
            rw [smul_smul, mul_comm]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Part 1: Establishes that nonzero generalized eigenvectors corresponding to pairwise
distinct eigenvalues of a linear operator `T` on an arbitrary vector space `V` are
linearly independent over `F`.
-/
theorem linear_independence_of_generalized_eigenvectors_part1
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (m : ℕ)
    (μ : Fin m → F)
    (h_distinct : Function.Injective μ)
    (v : Fin m → V)
    (h_mem : ∀ k : Fin m, v k ∈ genEigenspace T (μ k))
    (h_ne_zero : ∀ k : Fin m, v k ≠ 0) :
    LinearIndependent F v := by
  classical
  -- Milestone 1: Extract a positive annihilating exponent d k for each v k.
  have h_exists_d : ∀ k : Fin m,
      ∃ d : ℕ, 1 ≤ d ∧ ((T - μ k • (1 : Module.End F V)) ^ d) (v k) = 0 :=
    fun k => (mem_genEigenspace_iff T (μ k) (v k)).mp (h_mem k)
  choose d hd_pos hd_zero using h_exists_d
  -- Milestone 2: Prove linear independence via the finset linear combination criterion.
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  by_contra hak
  -- Milestone 3: Choose the minimal positive exponent r_k annihilating v_k.
  have h_ex : ∃ r : ℕ, 1 ≤ r ∧ ((T - μ k • (1 : Module.End F V)) ^ r) (v k) = 0 :=
    ⟨d k, hd_pos k, hd_zero k⟩
  let r : ℕ := Nat.find h_ex
  have hr_spec : 1 ≤ r ∧ ((T - μ k • (1 : Module.End F V)) ^ r) (v k) = 0 :=
    Nat.find_spec h_ex
  let w : V := ((T - μ k • (1 : Module.End F V)) ^ (r - 1)) (v k)
  have hw_ne : w ≠ 0 := by
    by_cases hr1 : r = 1
    · simpa [w, hr1] using h_ne_zero k
    · have hr_gt1 : 1 < r := lt_of_le_of_ne hr_spec.1 (Ne.symm hr1)
      intro hw0
      have h_lt : r - 1 < r := Nat.sub_lt (lt_trans zero_lt_one hr_gt1) zero_lt_one
      have h_ge1 : 1 ≤ r - 1 := Nat.le_sub_one_of_lt hr_gt1
      exact Nat.find_min h_ex h_lt ⟨h_ge1, hw0⟩
  have hw_eig : T w = μ k • w := by
    have h_step : (T - μ k • (1 : Module.End F V)) w = 0 := by
      have : r - 1 + 1 = r := Nat.sub_add_cancel hr_spec.1
      calc
        (T - μ k • (1 : Module.End F V)) w
            = ((T - μ k • (1 : Module.End F V)) ^ (r - 1 + 1)) (v k) := by
              rw [pow_succ']
              rfl
        _ = ((T - μ k • (1 : Module.End F V)) ^ r) (v k) := by rw [this]
        _ = 0 := hr_spec.2
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at h_step
    exact h_step
  -- Milestone 4: Construct the annihilating operator P and apply it to the relation.
  let s : Finset (Fin m) := Finset.univ.erase k
  let Q : Module.End F V :=
    s.noncommProd (fun j => (T - μ j • (1 : Module.End F V)) ^ d j)
      (fun i _ j _ _ => shift_pow_comm T (μ i) (μ j) (d i) (d j))
  let P : Module.End F V := Q * ((T - μ k • (1 : Module.End F V)) ^ (r - 1))
  have hP_other : ∀ j ∈ s, P (v j) = 0 := by
    intro j hj
    have h_comm : Commute ((T - μ k • (1 : Module.End F V)) ^ (r - 1)) Q :=
      Finset.noncommProd_commute _ _ _ _ fun i _ =>
        shift_pow_comm T (μ k) (μ i) (r - 1) (d i)
    have hQ_zero : Q (v j) = 0 := by
      let R : Module.End F V :=
        (s.erase j).noncommProd (fun i => (T - μ i • (1 : Module.End F V)) ^ d i)
          (fun i₁ _ i₂ _ _ => shift_pow_comm T (μ i₁) (μ i₂) (d i₁) (d i₂))
      have h_ins_erase : Q = ((T - μ j • (1 : Module.End F V)) ^ d j) * R := by
        have h_eq := Finset.noncommProd_insert_of_notMem (s.erase j) j
          (fun i => (T - μ i • (1 : Module.End F V)) ^ d i)
          (fun i₁ _ i₂ _ _ => shift_pow_comm T (μ i₁) (μ i₂) (d i₁) (d i₂))
          (Finset.notMem_erase j s)
        have h_set : insert j (s.erase j) = s := Finset.insert_erase hj
        simpa [Q, R, h_set] using h_eq
      rw [h_ins_erase]
      have h_comm_j : Commute ((T - μ j • (1 : Module.End F V)) ^ d j) R :=
        Finset.noncommProd_commute _ _ _ _ fun i _ =>
          shift_pow_comm T (μ j) (μ i) (d j) (d i)
      rw [h_comm_j.eq]
      change R (((T - μ j • (1 : Module.End F V)) ^ d j) (v j)) = 0
      rw [hd_zero j, map_zero]
    rw [show P = ((T - μ k • (1 : Module.End F V)) ^ (r - 1)) * Q from h_comm.symm.eq]
    change ((T - μ k • (1 : Module.End F V)) ^ (r - 1)) (Q (v j)) = 0
    rw [hQ_zero, map_zero]
  have hP_k : P (v k) = (∏ j ∈ s, (μ k - μ j) ^ d j) • w := by
    change Q w = _
    exact finset_prod_shift_pow_apply_eigenvector T (μ k) w hw_eig s μ d
  have h_sum_zero : a k • P (v k) = 0 := by
    have h1 : P (∑ j : Fin m, a j • v j) = 0 := by rw [ha, map_zero]
    rw [map_sum] at h1
    rw [← Finset.add_sum_erase Finset.univ (fun j => P (a j • v j)) (Finset.mem_univ k)] at h1
    have h_tail : ∑ j ∈ s, P (a j • v j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [map_smul, hP_other j hj, smul_zero]
    rw [h_tail, add_zero, map_smul] at h1
    exact h1
  -- Milestone 5: Deduce a contradiction from the nonzero scalar coefficient and w ≠ 0.
  rw [hP_k, smul_smul] at h_sum_zero
  have h_prod_ne : (∏ j ∈ s, (μ k - μ j) ^ d j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have h_sub_ne : μ k - μ j ≠ 0 := sub_ne_zero.mpr (fun h_eq => hjk (h_distinct h_eq).symm)
    exact pow_ne_zero (d j) h_sub_ne
  have h_coeff_ne : a k * ∏ j ∈ s, (μ k - μ j) ^ d j ≠ 0 := mul_ne_zero hak h_prod_ne
  exact (smul_eq_zero.mp h_sum_zero).elim h_coeff_ne hw_ne

/--
Part 2 (Direct Sum): Establishes that the generalized eigenspaces corresponding to
pairwise distinct eigenvalues of `T` satisfy the zero-representation criterion for
direct sums: if `u j ∈ G(μ j, T)` for each `j` and `∑ j, u j = 0`, then `u j = 0`
for all `j`.
-/
theorem linear_independence_of_generalized_eigenvectors_part2
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (m : ℕ)
    (μ : Fin m → F)
    (h_distinct : Function.Injective μ)
    (u : Fin m → V)
    (hu : ∀ j : Fin m, u j ∈ genEigenspace T (μ j))
    (h_sum : ∑ j : Fin m, u j = 0) :
    ∀ j : Fin m, u j = 0 := by
  classical
  by_contra h_not_all_zero
  push Not at h_not_all_zero
  -- Collect the indices with nonzero vectors.
  let J : Finset (Fin m) := Finset.univ.filter (fun j => u j ≠ 0)
  let e := J.equivFin
  let s : ℕ := J.card
  let μ' : Fin s → F := fun t => μ (e.symm t).val
  let v' : Fin s → V := fun t => u (e.symm t).val
  have h_dist' : Function.Injective μ' := by
    intro t₁ t₂ h
    apply e.symm.injective
    exact Subtype.ext (h_distinct h)
  have h_mem' : ∀ t : Fin s, v' t ∈ genEigenspace T (μ' t) :=
    fun t => hu (e.symm t).val
  have h_ne' : ∀ t : Fin s, v' t ≠ 0 := by
    intro t
    exact (Finset.mem_filter.mp (e.symm t).property).2
  have h_li : LinearIndependent F v' :=
    linear_independence_of_generalized_eigenvectors_part1 T s μ' h_dist' v' h_mem' h_ne'
  have h_sum' : ∑ t : Fin s, (1 : F) • v' t = 0 := by
    have h1 : ∑ t : Fin s, v' t = ∑ j ∈ J, u j := by
      refine Fintype.sum_equiv e.symm (fun t => u (e.symm t).val) (fun j => u j.val) (fun _ => rfl)
        |>.trans ?_
      exact Finset.sum_coe_sort J u
    have h2 : ∑ j ∈ J, u j = ∑ j : Fin m, u j := by
      refine Finset.sum_subset (Finset.subset_univ J) ?_
      intro j _ hj
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      exact hj
    simpa [one_smul, h1, h2] using h_sum
  have h_one_zero : ∀ t : Fin s, (1 : F) = 0 :=
    (Fintype.linearIndependent_iff.mp h_li) (fun _ => 1) h_sum'
  rcases h_not_all_zero with ⟨j₀, hj₀⟩
  have hJ_nonempty : J.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hs_pos : 0 < s := Finset.card_pos.mpr hJ_nonempty
  exact one_ne_zero (h_one_zero ⟨0, hs_pos⟩)

/--
Part 2 (Dimension Inequality): When `V` is finite-dimensional, the sum of the
dimensions of the generalized eigenspaces for pairwise distinct eigenvalues is at
most the dimension of `V`.
-/
theorem sum_finrank_genEigenspace_le
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : Module.End F V)
    (m : ℕ)
    (μ : Fin m → F)
    (h_distinct : Function.Injective μ) :
    ∑ j : Fin m, Module.finrank F (genEigenspace T (μ j)) ≤ Module.finrank F V := by
  let φ : (∀ j : Fin m, genEigenspace T (μ j)) →ₗ[F] V :=
    { toFun := fun u => ∑ j : Fin m, (u j : V)
      map_add' := by
        intro u v
        simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c u
        simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, Finset.smul_sum] }
  have h_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h_all_zero : ∀ j : Fin m, (u j : V) = 0 :=
      linear_independence_of_generalized_eigenvectors_part2 T m μ h_distinct
        (fun j => (u j : V)) (fun j => (u j).property) hu
    ext j
    exact h_all_zero j
  have h_le : Module.finrank F (∀ j : Fin m, genEigenspace T (μ j)) ≤ Module.finrank F V :=
    LinearMap.finrank_le_finrank_of_injective h_inj
  have h_pi : Module.finrank F (∀ j : Fin m, genEigenspace T (μ j)) =
      ∑ j : Fin m, Module.finrank F (genEigenspace T (μ j)) :=
    Module.finrank_pi_fintype F
  linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `linear_independence_of_generalized_eigenvectors_part1`
and `linear_independence_of_generalized_eigenvectors_part2` are jointly satisfiable
by a non-degenerate operator on `ℝ²` with two distinct eigenvalues `1` and `2`.
-/
lemma linear_independence_of_generalized_eigenvectors_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (μ : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)),
      Function.Injective μ ∧
      (∀ k : Fin 2, v k ∈ genEigenspace T (μ k)) ∧
      (∀ k : Fin 2, v k ≠ 0) ∧
      LinearIndependent ℝ v := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 2 * x 1
      map_add' := by
        intro x y; ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := by
        intro c x; ext i; fin_cases i
        · simp
        · simp; ring }
  let μ : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → (Fin 2 → ℝ) := ![Pi.single 0 1, Pi.single 1 1]
  have h_dist : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have h_mem : ∀ k : Fin 2, v k ∈ genEigenspace T (μ k) := by
    intro k
    rw [mem_genEigenspace_iff]
    refine ⟨1, le_rfl, ?_⟩
    rw [pow_one]
    ext i
    fin_cases k <;> fin_cases i <;> simp [T, μ, v]
  have h_ne : ∀ k : Fin 2, v k ≠ 0 := by
    intro k h0
    have := congr_fun h0 k
    fin_cases k <;> simp [v] at this
  exact ⟨T, μ, v, h_dist, h_mem, h_ne,
    linear_independence_of_generalized_eigenvectors_part1 T 2 μ h_dist v h_mem h_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.mem_genEigenspace_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_genEigenspace_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.linear_independence_of_generalized_eigenvectors_part1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_generalized_eigenvectors_part1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.linear_independence_of_generalized_eigenvectors_part2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_generalized_eigenvectors_part2

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.sum_finrank_genEigenspace_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_finrank_genEigenspace_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.linear_independence_of_generalized_eigenvectors_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_generalized_eigenvectors_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
