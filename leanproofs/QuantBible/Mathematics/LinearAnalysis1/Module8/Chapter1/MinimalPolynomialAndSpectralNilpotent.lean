import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Proposition 1 and Proposition 2: Minimal Polynomial and Spectral Characterization
  of Nilpotent Operators
# Markdown Proof: [[Proof of Minimal Polynomial and Spectral Characterization
  of Nilpotent Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8, Section 8A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`, `[Nontrivial V]`.
  For Proposition 2, `F` is specialized to `ℂ`.
-/

-- Zone 1: Targeted Imports (placed above module docstring per Lean 4 syntax)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

open Polynomial Module.End

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that the minimal polynomial of an endomorphism on a nontrivial finite-dimensional
vector space is not equal to `1`.
-/
private lemma minpoly_ne_one_of_nontrivial
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (N : Module.End F V) :
    minpoly F N ≠ 1 := by
  intro h_eq
  have h_aeval : aeval N (minpoly F N) = 0 := minpoly.aeval F N
  rw [h_eq, map_one] at h_aeval
  exact one_ne_zero h_aeval

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Establishes the minimal polynomial characterization of nilpotent operators: for a
finite-dimensional nontrivial vector space `V` over a field `F`, an operator
`N : Module.End F V`, and an integer `m ≥ 1`, `N` is nilpotent with index of
nilpotency `m` if and only if `minpoly F N = X ^ m`.
-/
theorem proposition_1_minpoly_nilpotent_iff
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (N : Module.End F V)
    (m : ℕ)
    (h_m : 1 ≤ m) :
    (N ^ m = 0 ∧ ∀ j : ℕ, 1 ≤ j → j < m → N ^ j ≠ 0) ↔
      minpoly F N = (X : F[X]) ^ m := by
  have _ : 1 ≤ m := h_m
  have h_int : IsIntegral F N := Algebra.IsIntegral.isIntegral N
  have h_monic : (minpoly F N).Monic := minpoly.monic h_int
  have h_ne_one : minpoly F N ≠ 1 := minpoly_ne_one_of_nontrivial N
  constructor
  · rintro ⟨h_pow_zero, h_min⟩
    -- Milestone 1: Since `N ^ m = 0`, `minpoly F N` divides `X ^ m`.
    have h_aeval_m : aeval N ((X : F[X]) ^ m) = 0 := by
      simp [h_pow_zero]
    have h_dvd : minpoly F N ∣ (X : F[X]) ^ m := minpoly.dvd F N h_aeval_m
    -- Milestone 2: Every monic divisor of `X ^ m` in `F[X]` is `X ^ k` for some `k ≤ m`.
    obtain ⟨k, h_k_le, h_assoc⟩ := (dvd_prime_pow Polynomial.prime_X m).mp h_dvd
    have h_eq_pow : minpoly F N = (X : F[X]) ^ k :=
      eq_of_monic_of_associated h_monic (monic_X_pow k) h_assoc
    -- Milestone 3: `k ≥ 1` because `minpoly F N ≠ 1`.
    have h_k_ge_one : 1 ≤ k := by
      by_contra h_lt
      have h_k_zero : k = 0 := by omega
      rw [h_k_zero, pow_zero] at h_eq_pow
      exact h_ne_one h_eq_pow
    -- Milestone 4: `N ^ k = 0` forces `m ≤ k` by minimality of `m`.
    have h_N_k : N ^ k = 0 := by
      have h_eval := minpoly.aeval F N
      rw [h_eq_pow] at h_eval
      simpa using h_eval
    have h_m_le_k : m ≤ k := by
      by_contra h_lt
      have h_k_lt : k < m := by omega
      exact h_min k h_k_ge_one h_k_lt h_N_k
    have h_k_eq_m : k = m := le_antisymm h_k_le h_m_le_k
    rw [h_eq_pow, h_k_eq_m]
  · intro h_minpoly
    constructor
    · -- Milestone 1: `N ^ m = aeval N (X ^ m) = aeval N (minpoly F N) = 0`.
      have h_eval := minpoly.aeval F N
      rw [h_minpoly] at h_eval
      simpa using h_eval
    · -- Milestone 2: For `1 ≤ j < m`, `N ^ j = 0` would imply `m ≤ j` by degree bound.
      intro j _h_j_ge h_j_lt h_N_j
      have h_aeval_j : aeval N ((X : F[X]) ^ j) = 0 := by
        simp [h_N_j]
      have h_dvd : (X : F[X]) ^ m ∣ (X : F[X]) ^ j := by
        rw [← h_minpoly]
        exact minpoly.dvd F N h_aeval_j
      have h_deg_le : ((X : F[X]) ^ m).natDegree ≤ ((X : F[X]) ^ j).natDegree :=
        natDegree_le_of_dvd h_dvd (pow_ne_zero j X_ne_zero)
      simp only [natDegree_X_pow] at h_deg_le
      omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 1)
/--
Certifies that all premises of `proposition_1_minpoly_nilpotent_iff` are jointly
satisfiable by the explicit nonzero nilpotent shift operator on `ℂ × ℂ` with
index of nilpotency `m = 2`.
-/
lemma proposition_1_witness :
    ∃ (N : Module.End ℂ (ℂ × ℂ)) (m : ℕ),
      1 ≤ m ∧
      N ≠ 0 ∧
      N ^ m = 0 ∧
      (∀ j : ℕ, 1 ≤ j → j < m → N ^ j ≠ 0) ∧
      minpoly ℂ N = (X : ℂ[X]) ^ m := by
  let N : Module.End ℂ (ℂ × ℂ) :=
    { toFun := fun p => (p.2, 0)
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp }
  have h_N_ne : N ≠ 0 := by
    intro h_zero
    have h_app : N (0, 1) = 0 := by simp [h_zero]
    simp [N] at h_app
  have h_N_sq : N ^ 2 = 0 := by
    apply LinearMap.ext
    intro p
    simp [pow_two, N]
  have h_min : ∀ j : ℕ, 1 ≤ j → j < 2 → N ^ j ≠ 0 := by
    intro j h_ge h_lt
    have h_j : j = 1 := by omega
    rw [h_j, pow_one]
    exact h_N_ne
  have h_mp : minpoly ℂ N = (X : ℂ[X]) ^ 2 :=
    (proposition_1_minpoly_nilpotent_iff N 2 (by norm_num)).mp ⟨h_N_sq, h_min⟩
  exact ⟨N, 2, by norm_num, h_N_ne, h_N_sq, h_min, h_mp⟩

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Establishes the spectral characterization of nilpotent operators on a finite-dimensional
nontrivial complex vector space: an operator `N : Module.End ℂ V` is nilpotent if and
only if its set of eigenvalues is `{0}`.
-/
theorem proposition_2_nilpotent_iff_eigenvalues_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (N : Module.End ℂ V) :
    IsNilpotent N ↔ {μ : ℂ | HasEigenvalue N μ} = {0} := by
  have h_int : IsIntegral ℂ N := Algebra.IsIntegral.isIntegral N
  have h_monic : (minpoly ℂ N).Monic := minpoly.monic h_int
  have h_ne_one : minpoly ℂ N ≠ 1 := minpoly_ne_one_of_nontrivial N
  constructor
  · rintro ⟨k, h_k⟩
    -- Milestone 1: Extract the minimal positive nilpotency index `m`.
    classical
    have h_ex : ∃ n : ℕ, 1 ≤ n ∧ N ^ n = 0 := by
      refine ⟨max k 1, le_max_right k 1, ?_⟩
      by_cases hk : k = 0
      · exfalso
        rw [hk, pow_zero] at h_k
        exact one_ne_zero h_k
      · rw [max_eq_left (by omega)]
        exact h_k
    let m := Nat.find h_ex
    have h_m_spec : 1 ≤ m ∧ N ^ m = 0 := Nat.find_spec h_ex
    have h_m_min : ∀ j : ℕ, 1 ≤ j → j < m → N ^ j ≠ 0 := by
      intro j h_ge h_lt h_zero
      exact Nat.find_min h_ex h_lt ⟨h_ge, h_zero⟩
    -- Milestone 2: Apply Proposition 1 to get `minpoly ℂ N = X ^ m`.
    have h_mp : minpoly ℂ N = (X : ℂ[X]) ^ m :=
      (proposition_1_minpoly_nilpotent_iff N m h_m_spec.1).mp ⟨h_m_spec.2, h_m_min⟩
    -- Milestone 3: Identify eigenvalues with roots of `X ^ m`.
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [Module.End.hasEigenvalue_iff_isRoot]
    rw [h_mp, IsRoot.def, eval_pow, eval_X]
    exact pow_eq_zero_iff (by omega)
  · intro h_spec
    -- Milestone 1: Factor the monic complex minimal polynomial into linear factors.
    have h_splits : (minpoly ℂ N).Splits := IsAlgClosed.splits (minpoly ℂ N)
    have h_eq_prod :
        minpoly ℂ N = ((minpoly ℂ N).roots.map fun a => (X : ℂ[X]) - C a).prod := by
      simpa [h_monic.leadingCoeff] using h_splits.eq_prod_roots
    -- Milestone 2: Every root of `minpoly ℂ N` is an eigenvalue, hence equals `0`.
    have h_roots_zero : ∀ a ∈ (minpoly ℂ N).roots, a = 0 := by
      intro a ha
      have h_root : (minpoly ℂ N).IsRoot a := isRoot_of_mem_roots ha
      have h_eig : HasEigenvalue N a :=
        (Module.End.hasEigenvalue_iff_isRoot).mpr h_root
      have h_mem : a ∈ ({0} : Set ℂ) := by
        rw [← h_spec]
        exact h_eig
      exact Set.mem_singleton_iff.mp h_mem
    -- Milestone 3: Deduce `minpoly ℂ N = X ^ m` with `m = (minpoly ℂ N).natDegree ≥ 1`.
    have h_map :
        (minpoly ℂ N).roots.map (fun a => (X : ℂ[X]) - C a) =
          Multiset.replicate (minpoly ℂ N).roots.card (X : ℂ[X]) := by
      calc
        (minpoly ℂ N).roots.map (fun a => (X : ℂ[X]) - C a)
            = (minpoly ℂ N).roots.map (fun _ => (X : ℂ[X])) := by
                refine Multiset.map_congr rfl fun a ha => ?_
                simp [h_roots_zero a ha]
        _ = Multiset.replicate (minpoly ℂ N).roots.card (X : ℂ[X]) := by
                simp [Multiset.map_const']
    have h_mp_pow : minpoly ℂ N = (X : ℂ[X]) ^ (minpoly ℂ N).roots.card := by
      conv_lhs => rw [h_eq_prod, h_map, Multiset.prod_replicate]
    have h_m_ge : 1 ≤ (minpoly ℂ N).roots.card := by
      by_contra h_lt
      have h_zero : (minpoly ℂ N).roots.card = 0 := by omega
      rw [h_zero, pow_zero] at h_mp_pow
      exact h_ne_one h_mp_pow
    -- Milestone 4: Apply Proposition 1 to conclude `IsNilpotent N`.
    have h_nil :=
      (proposition_1_minpoly_nilpotent_iff N (minpoly ℂ N).roots.card h_m_ge).mpr h_mp_pow
    exact ⟨(minpoly ℂ N).roots.card, h_nil.1⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 2)
/--
Certifies that all premises of `proposition_2_nilpotent_iff_eigenvalues_eq_zero`
are jointly satisfiable by the nonzero nilpotent shift operator on `ℂ × ℂ`.
-/
lemma proposition_2_witness :
    ∃ (N : Module.End ℂ (ℂ × ℂ)),
      N ≠ 0 ∧
      IsNilpotent N ∧
      {μ : ℂ | HasEigenvalue N μ} = {0} := by
  obtain ⟨N, m, _h_m, h_N_ne, h_pow_zero, _h_min, _h_mp⟩ := proposition_1_witness
  have h_nil : IsNilpotent N := ⟨m, h_pow_zero⟩
  have h_spec : {μ : ℂ | HasEigenvalue N μ} = {0} :=
    (proposition_2_nilpotent_iff_eigenvalues_eq_zero N).mp h_nil
  exact ⟨N, h_N_ne, h_nil, h_spec⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.proposition_1_minpoly_nilpotent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_minpoly_nilpotent_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.proposition_2_nilpotent_iff_eigenvalues_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_nilpotent_iff_eigenvalues_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
