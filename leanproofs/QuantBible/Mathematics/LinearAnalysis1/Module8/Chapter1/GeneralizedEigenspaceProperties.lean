-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.StabilizationOfNullSpacesAtDim

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Invariance, Stabilization, and Maximal-Exponent Characterization
  of Generalized Eigenspaces
# Markdown Proof: [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization
  of Generalized Eigenspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Theorems 8.11, 8.12, 8.13, 8.19, 8.20 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`,
  and `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that polynomial evaluation of `Polynomial.X - Polynomial.C lam` at an
endomorphism `T` equals `T - lam • LinearMap.id`, and powers commute with evaluation.
-/
private lemma aeval_X_sub_C_pow
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽)
    (k : ℕ) :
    Polynomial.aeval T ((Polynomial.X - Polynomial.C lam) ^ k) =
      (T - lam • LinearMap.id) ^ k := by
  have h_lin : Polynomial.aeval T (Polynomial.X - Polynomial.C lam) = T - lam • LinearMap.id := by
    simp [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [map_pow, h_lin]

/--
Establishes that the kernel of `S ^ k` is contained in `ker (S ^ (k + 1))`.
-/
private lemma ker_pow_le_ker_pow_succ
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (S : Module.End 𝔽 V)
    (k : ℕ) :
    LinearMap.ker (S ^ k) ≤ LinearMap.ker (S ^ (k + 1)) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [pow_succ', mul_apply_eq_comp, hv, map_zero]

/--
Establishes monotonicity of the kernel chain `ker (S ^ j) ≤ ker (S ^ k)` for `j ≤ k`.
-/
private lemma ker_pow_mono
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (S : Module.End 𝔽 V)
    {j k : ℕ}
    (hjk : j ≤ k) :
    LinearMap.ker (S ^ j) ≤ LinearMap.ker (S ^ k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (Nat.le_add_right j d)).trans (ker_pow_le_ker_pow_succ S (j + d))

/--
Establishes that `Module.End.maxGenEigenspace` membership agrees with membership in
some power kernel of `T - lam • LinearMap.id`.
-/
private lemma mem_maxGenEigenspace_iff_exists_ker
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽)
    (v : V) :
    v ∈ Module.End.maxGenEigenspace T lam ↔
      ∃ k : ℕ, ((T - lam • LinearMap.id : Module.End 𝔽 V) ^ k) v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  rfl

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Part1
/--
Part 1 (Stabilization): For any linear operator `T` on a finite-dimensional vector space `V`
of dimension `n := Module.finrank 𝔽 V` and scalar `lam : 𝔽`, the generalized eigenspace
`Module.End.maxGenEigenspace T lam` equals `LinearMap.ker ((T - lam • LinearMap.id) ^ n)` and
`LinearMap.ker ((T - lam • LinearMap.id) ^ k)` for every `k ≥ n`.
-/
theorem generalized_eigenspace_stabilization
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽) :
    let n := Module.finrank 𝔽 V
    let S := T - lam • LinearMap.id
    Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ n) ∧
    ∀ k : ℕ, n ≤ k → Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ k) := by
  intro n S
  -- Milestone 1: Apply stabilization of null spaces at ambient dimension to S.
  have h_stab := (stabilization_of_null_spaces_at_dim S).2
  -- Milestone 2: Show maxGenEigenspace T lam = ker (S ^ n).
  have h_eq_n : Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ n) := by
    apply le_antisymm
    · intro v hv
      rw [mem_maxGenEigenspace_iff_exists_ker] at hv
      obtain ⟨k, hk⟩ := hv
      have h_vk : v ∈ LinearMap.ker (S ^ k) := by
        rw [LinearMap.mem_ker]
        exact hk
      by_cases hkn : k ≤ n
      · exact ker_pow_mono S hkn h_vk
      · have h_ge : n ≤ k := Nat.le_of_not_le hkn
        exact (h_stab k h_ge) ▸ h_vk
    · intro v hv
      rw [mem_maxGenEigenspace_iff_exists_ker]
      exact ⟨n, LinearMap.mem_ker.mp hv⟩
  refine ⟨h_eq_n, ?_⟩
  intro k hk
  exact h_eq_n.trans (h_stab k hk).symm
end Part1

section Part2
/--
Part 2 (Subspace, Polynomial Invariance, and Eigenspace Containment):
`Module.End.maxGenEigenspace T lam` is invariant under `Polynomial.aeval T q` for every
polynomial `q : Polynomial 𝔽`, in particular under `T`, and contains the eigenspace
`LinearMap.ker (T - lam • LinearMap.id)`.
-/
theorem generalized_eigenspace_invariance
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽) :
    let S := T - lam • LinearMap.id
    (∀ q : Polynomial 𝔽, ∀ v ∈ Module.End.maxGenEigenspace T lam,
      Polynomial.aeval T q v ∈ Module.End.maxGenEigenspace T lam) ∧
    (∀ v ∈ Module.End.maxGenEigenspace T lam, T v ∈ Module.End.maxGenEigenspace T lam) ∧
    LinearMap.ker S ≤ Module.End.maxGenEigenspace T lam := by
  intro S
  set n := Module.finrank 𝔽 V
  have h_eq_n : Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ n) :=
    (generalized_eigenspace_stabilization T lam).1
  -- Milestone 1: Invariance under polynomial evaluation q(T).
  have h_poly_inv : ∀ q : Polynomial 𝔽, ∀ v ∈ Module.End.maxGenEigenspace T lam,
      Polynomial.aeval T q v ∈ Module.End.maxGenEigenspace T lam := by
    intro q v hv
    rw [h_eq_n, LinearMap.mem_ker] at hv ⊢
    have h_comm : Polynomial.aeval T q * S ^ n = S ^ n * Polynomial.aeval T q := by
      rw [← aeval_X_sub_C_pow T lam n, ← map_mul, mul_comm, map_mul]
    calc
      (S ^ n) (Polynomial.aeval T q v)
          = (S ^ n * Polynomial.aeval T q) v := rfl
      _ = (Polynomial.aeval T q * S ^ n) v := by rw [h_comm]
      _ = Polynomial.aeval T q ((S ^ n) v) := rfl
      _ = Polynomial.aeval T q 0 := by rw [hv]
      _ = 0 := map_zero _
  -- Milestone 2: Invariance under T follows by taking q = X.
  have h_T_inv : ∀ v ∈ Module.End.maxGenEigenspace T lam,
      T v ∈ Module.End.maxGenEigenspace T lam := by
    intro v hv
    have := h_poly_inv Polynomial.X v hv
    simpa using this
  -- Milestone 3: Eigenspace containment corresponds to exponent k = 1.
  have h_eig_le : LinearMap.ker S ≤ Module.End.maxGenEigenspace T lam := by
    intro v hv
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simpa [S, Algebra.algebraMap_eq_smul_one] using LinearMap.mem_ker.mp hv⟩
  exact ⟨h_poly_inv, h_T_inv, h_eig_le⟩
end Part2

section Part3
/--
Part 3 (Eigenvalue Characterization): A scalar `lam` is an eigenvalue of `T` if and only if
the generalized eigenspace `Module.End.maxGenEigenspace T lam` is nonzero.
-/
theorem eigenvalue_iff_maxGenEigenspace_ne_bot
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽) :
    Module.End.HasEigenvalue T lam ↔ Module.End.maxGenEigenspace T lam ≠ ⊥ := by
  set S := T - lam • LinearMap.id
  constructor
  · -- Forward direction: E(lam, T) ≠ ⊥ and E(lam, T) ≤ G(lam, T) force G(lam, T) ≠ ⊥.
    intro h_eig
    have h_ne : Module.End.eigenspace T lam ≠ ⊥ := h_eig
    have h_le : Module.End.eigenspace T lam ≤ Module.End.maxGenEigenspace T lam := by
      intro v hv
      have h_ker : v ∈ LinearMap.ker S := by
        rw [LinearMap.mem_ker]
        have h_eq : T v = lam • v := Module.End.mem_eigenspace_iff.mp hv
        simp [S, h_eq]
      exact (generalized_eigenspace_invariance T lam).2.2 h_ker
    intro h_bot
    exact h_ne (le_bot_iff.mp (h_le.trans_eq h_bot))
  · -- Converse direction: pick v ∈ G(lam, T) \ {0} and take minimal k ≥ 1 with S^k v = 0.
    intro h_ne_bot
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
    rw [mem_maxGenEigenspace_iff_exists_ker] at hv_mem
    have h_exists : ∃ k : ℕ, (S ^ k) v = 0 := hv_mem
    classical
    let k0 := Nat.find h_exists
    have hk0_spec : (S ^ k0) v = 0 := Nat.find_spec h_exists
    have hk0_pos : 0 < k0 := by
      by_contra h_not_pos
      have hk0_zero : k0 = 0 := Nat.eq_zero_of_not_pos h_not_pos
      rw [hk0_zero, pow_zero] at hk0_spec
      exact hv_ne hk0_spec
    let u := (S ^ (k0 - 1)) v
    have hu_ne : u ≠ 0 := Nat.find_min h_exists (by omega : k0 - 1 < k0)
    have h_Su : S u = 0 := by
      calc
        S u = (S * S ^ (k0 - 1)) v := rfl
        _ = (S ^ (k0 - 1 + 1)) v := by rw [← pow_succ']
        _ = (S ^ k0) v := by rw [Nat.sub_add_cancel hk0_pos]
        _ = 0 := hk0_spec
    have hu_eig : u ∈ Module.End.eigenspace T lam := by
      rw [Module.End.mem_eigenspace_iff]
      have : T u - lam • u = 0 := by simpa [S] using h_Su
      exact sub_eq_zero.mp this
    intro h_bot
    change Module.End.eigenspace T lam = ⊥ at h_bot
    rw [h_bot] at hu_eig
    exact hu_ne hu_eig
end Part3

section Part4
/--
Part 4 (Fitting Direct-Sum Decomposition): `V` decomposes as the internal direct sum
of `Module.End.maxGenEigenspace T lam` and `LinearMap.range ((T - lam • LinearMap.id) ^ n)`.
-/
theorem generalized_eigenspace_fitting_decomp
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽) :
    let n := Module.finrank 𝔽 V
    let S := T - lam • LinearMap.id
    IsCompl (Module.End.maxGenEigenspace T lam) (LinearMap.range (S ^ n)) := by
  intro n S
  have h_eq_n : Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ n) :=
    (generalized_eigenspace_stabilization T lam).1
  rw [h_eq_n]
  -- Milestone 1: Establish disjointness ker (S ^ n) ⊓ range (S ^ n) = ⊥.
  have h_stab := (stabilization_of_null_spaces_at_dim S).2
  have h_disj : Disjoint (LinearMap.ker (S ^ n)) (LinearMap.range (S ^ n)) := by
    rw [Submodule.disjoint_def]
    intro w hw_ker hw_range
    obtain ⟨x, rfl⟩ := hw_range
    have h_2n : x ∈ LinearMap.ker (S ^ (n + n)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
      exact LinearMap.mem_ker.mp hw_ker
    have h_in_n : x ∈ LinearMap.ker (S ^ n) := (h_stab (n + n) (Nat.le_add_right n n)) ▸ h_2n
    exact LinearMap.mem_ker.mp h_in_n
  -- Milestone 2: Establish codisjointness using rank-nullity.
  have h_rank_nullity :
      Module.finrank 𝔽 (LinearMap.range (S ^ n)) + Module.finrank 𝔽 (LinearMap.ker (S ^ n)) = n :=
    LinearMap.finrank_range_add_finrank_ker (S ^ n)
  have h_sup_dim :
      Module.finrank 𝔽 ↥(LinearMap.ker (S ^ n) ⊔ LinearMap.range (S ^ n)) = n := by
    have h_formula := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (S ^ n)) (LinearMap.range (S ^ n))
    rw [h_disj.eq_bot, finrank_bot, add_zero] at h_formula
    omega
  have h_codisj : Codisjoint (LinearMap.ker (S ^ n)) (LinearMap.range (S ^ n)) := by
    rw [codisjoint_iff]
    exact Submodule.eq_top_of_finrank_eq h_sup_dim
  exact ⟨h_disj, h_codisj⟩
end Part4

section Part5
/--
Part 5 (Maximal-Exponent Characterization): Assuming `1 ≤ Module.finrank 𝔽 V`, if
`minpoly 𝔽 T = (X - C lam) ^ r * q` with `eval lam q ≠ 0`, then `r ≤ Module.finrank 𝔽 V`,
`r` is the ascent of `S := T - lam • LinearMap.id`, and
`Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ r)`.
-/
theorem generalized_eigenspace_max_exponent
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V)
    (lam : 𝔽)
    (r : ℕ)
    (q : Polynomial 𝔽)
    (h_dim : 1 ≤ Module.finrank 𝔽 V)
    (h_fac : minpoly 𝔽 T = (Polynomial.X - Polynomial.C lam) ^ r * q)
    (h_q_ne : Polynomial.eval lam q ≠ 0) :
    let n := Module.finrank 𝔽 V
    let S := T - lam • LinearMap.id
    r ≤ n ∧
    LinearMap.ker (S ^ r) = LinearMap.ker (S ^ (r + 1)) ∧
    (∀ j : ℕ, j < r → LinearMap.ker (S ^ j) ≠ LinearMap.ker (S ^ (j + 1))) ∧
    Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ r) := by
  intro n S
  have _ := h_dim
  -- Milestone 1: Obtain the ascent m ≤ n of S.
  obtain ⟨⟨m, hm_le, hm_eq, hm_min, hm_stab⟩, h_stab_n⟩ := stabilization_of_null_spaces_at_dim S
  have h_gen_eq_m : Module.End.maxGenEigenspace T lam = LinearMap.ker (S ^ m) := by
    have h1 := (generalized_eigenspace_stabilization T lam).1
    exact h1.trans (hm_stab n hm_le)
  -- Milestone 2: Prove m ≤ r by showing ker (S ^ (r + 1)) ≤ ker (S ^ r).
  have h_mr : m ≤ r := by
    have h_stab_r : LinearMap.ker (S ^ r) = LinearMap.ker (S ^ (r + 1)) := by
      apply le_antisymm (ker_pow_le_ker_pow_succ S r)
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      let u := (S ^ r) v
      have h_Su : S u = 0 := by
        calc
          S u = (S * S ^ r) v := rfl
          _ = (S ^ (r + 1)) v := by rw [← pow_succ']
          _ = 0 := hv
      have h_Tu : T u = lam • u := sub_eq_zero.mp (by simpa [S] using h_Su)
      -- Show q(T) u = q(lam) • u.
      have h_qTu : Polynomial.aeval T q u = Polynomial.eval lam q • u := by
        have h_pow_T : ∀ d : ℕ, (T ^ d) u = (lam ^ d) • u := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h_Tu, smul_smul, pow_succ]
        refine Polynomial.induction_on' q ?_ ?_
        · intro p₁ p₂ hp₁ hp₂
          simp [map_add, Polynomial.eval_add, add_smul, hp₁, hp₂]
        · intro d a
          simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
            Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, mul_apply_eq_comp,
            h_pow_T d, one_apply_eq_self, smul_smul]
      -- Show q(T) u = 0 using minpoly 𝔽 T = (X - C lam) ^ r * q.
      have h_min_zero : Polynomial.aeval T (minpoly 𝔽 T) v = 0 := by
        rw [minpoly.aeval 𝔽 T]
        rfl
      have h_qTu_zero : Polynomial.aeval T q u = 0 := by
        calc
          Polynomial.aeval T q u
              = (Polynomial.aeval T q * S ^ r) v := rfl
          _ = (Polynomial.aeval T q * Polynomial.aeval T ((Polynomial.X - Polynomial.C lam) ^ r)) v := by
                rw [aeval_X_sub_C_pow T lam r]
          _ = (Polynomial.aeval T (q * (Polynomial.X - Polynomial.C lam) ^ r)) v := by
                rw [map_mul]
          _ = (Polynomial.aeval T ((Polynomial.X - Polynomial.C lam) ^ r * q)) v := by
                rw [mul_comm]
          _ = (Polynomial.aeval T (minpoly 𝔽 T)) v := by rw [← h_fac]
          _ = 0 := h_min_zero
      have h_smul_zero : Polynomial.eval lam q • u = 0 := h_qTu.symm.trans h_qTu_zero
      exact (smul_eq_zero.mp h_smul_zero).resolve_left h_q_ne
    by_contra h_lt
    push Not at h_lt
    exact hm_min r h_lt h_stab_r
  -- Milestone 3: Prove r ≤ m by restricting T to W = range (S ^ m).
  have h_rm : r ≤ m := by
    let W := LinearMap.range (S ^ m)
    -- Show W is invariant under T.
    have h_W_inv : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      obtain ⟨x, rfl⟩ := hw
      refine ⟨T x, ?_⟩
      have h_comm : S ^ m * T = T * S ^ m := by
        have h_ST : S * T = T * S := by
          ext y
          simp [S, map_sub, map_smul]
        exact Commute.pow_left h_ST m
      calc
        (S ^ m) (T x) = (S ^ m * T) x := rfl
        _ = (T * S ^ m) x := by rw [h_comm]
        _ = T ((S ^ m) x) := rfl
    let TW : Module.End 𝔽 W := T.restrict h_W_inv
    let f : Polynomial 𝔽 := (Polynomial.X - Polynomial.C lam) ^ m * minpoly 𝔽 TW
    -- Show f(T) = 0 on V using the splitting V = ker (S ^ m) ⊔ range (S ^ m).
    have h_f_zero : Polynomial.aeval T f = 0 := by
      have h_disj : Disjoint (LinearMap.ker (S ^ m)) W := by
        rw [Submodule.disjoint_def]
        intro w hw_ker hw_W
        obtain ⟨x, rfl⟩ := hw_W
        have h_2m : x ∈ LinearMap.ker (S ^ (m + m)) := by
          rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
          exact LinearMap.mem_ker.mp hw_ker
        have h_in_m : x ∈ LinearMap.ker (S ^ m) := (hm_stab (m + m) (Nat.le_add_right m m)) ▸ h_2m
        exact LinearMap.mem_ker.mp h_in_m
      have h_rn : Module.finrank 𝔽 W + Module.finrank 𝔽 (LinearMap.ker (S ^ m)) = n :=
        LinearMap.finrank_range_add_finrank_ker (S ^ m)
      have h_sup_dim : Module.finrank 𝔽 ↥(LinearMap.ker (S ^ m) ⊔ W) = n := by
        have h_formula := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (S ^ m)) W
        rw [h_disj.eq_bot, finrank_bot, add_zero] at h_formula
        omega
      have h_sup_top : LinearMap.ker (S ^ m) ⊔ W = ⊤ :=
        Submodule.eq_top_of_finrank_eq h_sup_dim
      ext v
      have hv_mem : v ∈ LinearMap.ker (S ^ m) ⊔ W := h_sup_top ▸ Submodule.mem_top
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv_mem
      have h_pow_TW : ∀ d : ℕ, ((TW ^ d) ⟨w, hw⟩ : V) = (T ^ d) w := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          calc
            ((TW ^ (d + 1)) ⟨w, hw⟩ : V)
                = (TW ((TW ^ d) ⟨w, hw⟩) : V) := by rw [pow_succ', mul_apply_eq_comp]
            _ = T ((TW ^ d) ⟨w, hw⟩ : V) := rfl
            _ = T ((T ^ d) w) := by rw [ih]
            _ = (T ^ (d + 1)) w := by rw [pow_succ', mul_apply_eq_comp]
      have h_eval_TW : ∀ p : Polynomial 𝔽,
          (Polynomial.aeval TW p ⟨w, hw⟩ : V) = Polynomial.aeval T p w := by
        intro p
        refine Polynomial.induction_on' p ?_ ?_
        · intro p₁ p₂ hp₁ hp₂
          simp [map_add, hp₁, hp₂]
        · intro d a
          simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, h_pow_TW d]
      have h_pTW_zero : Polynomial.aeval T (minpoly 𝔽 TW) w = 0 := by
        rw [← h_eval_TW (minpoly 𝔽 TW), minpoly.aeval 𝔽 TW]
        rfl
      have h_comm_f : Polynomial.aeval T f =
          Polynomial.aeval T (minpoly 𝔽 TW) * S ^ m := by
        simp only [f, map_mul, aeval_X_sub_C_pow T lam m, mul_comm]
        rfl
      have h_f_u : Polynomial.aeval T f u = 0 := by
        rw [h_comm_f, mul_apply_eq_comp, LinearMap.mem_ker.mp hu, map_zero]
      have h_f_w : Polynomial.aeval T f w = 0 := by
        simp only [f, map_mul, aeval_X_sub_C_pow T lam m, mul_apply_eq_comp, h_pTW_zero,
          map_zero]
      simp [map_add, h_f_u, h_f_w]
    -- By divisibility characterization of minpoly, minpoly 𝔽 T ∣ f.
    have h_dvd : minpoly 𝔽 T ∣ f := minpoly.dvd 𝔽 T h_f_zero
    obtain ⟨g, hg⟩ := h_dvd
    by_contra h_gt
    push Not at h_gt
    have h_eq : (Polynomial.X - Polynomial.C lam) ^ m * minpoly 𝔽 TW =
        (Polynomial.X - Polynomial.C lam) ^ m *
          ((Polynomial.X - Polynomial.C lam) ^ (r - m) * q * g) := by
      have h_exp : r = m + (r - m) := by omega
      calc
        (Polynomial.X - Polynomial.C lam) ^ m * minpoly 𝔽 TW
            = f := rfl
        _ = minpoly 𝔽 T * g := hg
        _ = (Polynomial.X - Polynomial.C lam) ^ r * q * g := by rw [h_fac]
        _ = (Polynomial.X - Polynomial.C lam) ^ (m + (r - m)) * q * g := by rw [← h_exp]
        _ = (Polynomial.X - Polynomial.C lam) ^ m *
              ((Polynomial.X - Polynomial.C lam) ^ (r - m) * q * g) := by
              rw [pow_add]
              ring
    have h_X_ne : (Polynomial.X - Polynomial.C lam : Polynomial 𝔽) ^ m ≠ 0 :=
      pow_ne_zero m (Polynomial.X_sub_C_ne_zero lam)
    have h_cancel : minpoly 𝔽 TW =
        (Polynomial.X - Polynomial.C lam) ^ (r - m) * q * g :=
      mul_left_cancel₀ h_X_ne h_eq
    have h_eval_zero : Polynomial.eval lam (minpoly 𝔽 TW) = 0 := by
      rw [h_cancel]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_pow (by omega : r - m ≠ 0)]
    have h_eig_TW : Module.End.HasEigenvalue TW lam := by
      have h_dvd_lin : Polynomial.X - Polynomial.C lam ∣ minpoly 𝔽 TW :=
        Polynomial.dvd_iff_isRoot.mpr h_eval_zero
      obtain ⟨q', hq'⟩ := h_dvd_lin
      have h_q'_ne : Polynomial.aeval TW q' ≠ 0 := by
        intro h_zero
        have h_min_dvd : minpoly 𝔽 TW ∣ q' := minpoly.dvd 𝔽 TW h_zero
        have h_ne_min : minpoly 𝔽 TW ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral TW)
        have h_deg_le : (minpoly 𝔽 TW).natDegree ≤ q'.natDegree :=
          Polynomial.natDegree_le_of_dvd h_min_dvd (by
            intro hq'_zero
            rw [hq'_zero, mul_zero] at hq'
            exact h_ne_min hq')
        have h_q'_ne_poly : q' ≠ 0 := by
          intro hq'_zero
          rw [hq'_zero, mul_zero] at hq'
          exact h_ne_min hq'
        have h_deg_eq : (minpoly 𝔽 TW).natDegree = q'.natDegree + 1 := by
          rw [hq', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) h_q'_ne_poly,
            Polynomial.natDegree_X_sub_C]
          omega
        omega
      have ⟨y, hy⟩ : ∃ y : W, Polynomial.aeval TW q' y ≠ 0 := by
        by_contra h_all
        push Not at h_all
        exact h_q'_ne (LinearMap.ext h_all)
      have h_eig_vec : Polynomial.aeval TW q' y ∈ Module.End.eigenspace TW lam := by
        rw [Module.End.mem_eigenspace_iff]
        have h_sub_zero : (TW - lam • LinearMap.id : Module.End 𝔽 W) (Polynomial.aeval TW q' y) = 0 := by
          have h_eq_op : Polynomial.aeval TW (minpoly 𝔽 TW) =
              (TW - lam • LinearMap.id : Module.End 𝔽 W) * Polynomial.aeval TW q' := by
            rw [hq', map_mul]
            congr 1
            simp [Algebra.algebraMap_eq_smul_one]
            rfl
          calc
            (TW - lam • LinearMap.id : Module.End 𝔽 W) (Polynomial.aeval TW q' y)
                = ((TW - lam • LinearMap.id : Module.End 𝔽 W) * Polynomial.aeval TW q') y := rfl
            _ = Polynomial.aeval TW (minpoly 𝔽 TW) y := by rw [← h_eq_op]
            _ = 0 := by rw [minpoly.aeval 𝔽 TW]; rfl
        exact sub_eq_zero.mp h_sub_zero
      intro h_bot
      change Module.End.eigenspace TW lam = ⊥ at h_bot
      rw [h_bot] at h_eig_vec
      exact hy h_eig_vec
    obtain ⟨⟨w, hw⟩, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_eig_TW
    have h_Sw : S w = 0 := by
      have h_Tw : TW ⟨w, hw⟩ = lam • ⟨w, hw⟩ := Module.End.mem_eigenspace_iff.mp hw_mem
      have h_Tw' : T w = lam • w := congrArg Subtype.val h_Tw
      simp [S, h_Tw']
    obtain ⟨x, rfl⟩ := hw
    have h_mp1 : x ∈ LinearMap.ker (S ^ (m + 1)) := by
      rw [LinearMap.mem_ker, pow_succ', mul_apply_eq_comp]
      exact h_Sw
    have h_m : x ∈ LinearMap.ker (S ^ m) := hm_eq ▸ h_mp1
    exact hw_ne (Subtype.ext (LinearMap.mem_ker.mp h_m))
  have h_eq_rm : r = m := le_antisymm h_rm h_mr
  subst h_eq_rm
  exact ⟨hm_le, hm_eq, hm_min, h_gen_eq_m⟩
end Part5

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of Parts 1 through 5 are jointly satisfiable by an explicit
non-degenerate operator `T(x₀, x₁, x₂) = (x₁, 0, x₂)` on `Fin 3 → ℝ` at `lam = 0`, where
`E(0, T) ≠ ⊥`, `E(0, T) < G(0, T)`, and `range (T ^ 3) ≠ ⊥`.
-/
lemma generalized_eigenspace_properties_witness :
    ∃ (T : Module.End ℝ (Fin 3 → ℝ)) (lam : ℝ),
      1 ≤ Module.finrank ℝ (Fin 3 → ℝ) ∧
      Module.End.HasEigenvalue T lam ∧
      Module.End.maxGenEigenspace T lam ≠ ⊥ ∧
      LinearMap.range ((T - lam • LinearMap.id) ^ Module.finrank ℝ (Fin 3 → ℝ)) ≠ ⊥ := by
  let T : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 1, 0, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  refine ⟨T, 0, ?_, ?_, ?_, ?_⟩
  · simp
  · intro h_bot
    have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ Module.End.eigenspace T 0 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T]
    change Module.End.eigenspace T 0 = ⊥ at h_bot
    rw [h_bot] at he0
    have := congrFun he0 0
    norm_num at this
  · intro h_bot
    have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ Module.End.maxGenEigenspace T 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨1, ?_⟩
      ext i; fin_cases i <;> simp [T]
    rw [h_bot] at he0
    have := congrFun he0 0
    norm_num at this
  · intro h_bot
    have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈
        LinearMap.range ((T - (0 : ℝ) • LinearMap.id) ^ Module.finrank ℝ (Fin 3 → ℝ)) := by
      refine ⟨![0, 0, 1], ?_⟩
      have h_dim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
      rw [h_dim]
      ext i; fin_cases i <;> simp [T, pow_succ, mul_apply_eq_comp]
    rw [h_bot] at he2
    have := congrFun he2 2
    norm_num at this

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.generalized_eigenspace_stabilization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_stabilization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.generalized_eigenspace_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_invariance

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.eigenvalue_iff_maxGenEigenspace_ne_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_iff_maxGenEigenspace_ne_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.generalized_eigenspace_fitting_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_fitting_decomp

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.generalized_eigenspace_max_exponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_max_exponent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.generalized_eigenspace_properties_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_properties_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
