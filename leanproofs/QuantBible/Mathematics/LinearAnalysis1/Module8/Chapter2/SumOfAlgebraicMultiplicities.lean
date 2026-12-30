import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Chapter 2 (Generalized Eigenspace Decomposition)
# Target: Theorem: Sum of Algebraic Multiplicities Equals Ambient Dimension
# Markdown Proof: [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorems 8.21 & 8.22
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[DecidableEq ℂ]` is invoked locally via
  `classical` where needed.
-/

-- Zone 1: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

-- Zone 2: Private Algebraic Helper Lemmas
/--
For a finite-dimensional complex vector space `V`, the sum of `finrank` over an
independent finite family of submodules equals the `finrank` of their supremum.
-/
private lemma finrank_iSup_eq_sum_of_independent
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ι : Type*} (s : Finset ι) (p : ι → Submodule ℂ V)
    (h_ind : iSupIndep p) :
    Module.finrank ℂ (⨆ i ∈ s, p i : Submodule ℂ V) = ∑ i ∈ s, Module.finrank ℂ (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a t ha ih =>
    have h_disj : Disjoint (p a) (⨆ i ∈ t, p i) :=
      h_ind.disjoint_biSup ha
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have h_sup_add := Submodule.finrank_sup_add_finrank_inf_eq (p a) (⨆ i ∈ t, p i)
    rw [h_disj.eq_bot, finrank_bot, add_zero] at h_sup_add
    rw [h_sup_add, ih]

/--
If `μ` is not an eigenvalue of `T`, then the maximal generalized eigenspace
`T.maxGenEigenspace μ` is the zero submodule.
-/
private lemma maxGenEigenspace_eq_bot_of_not_hasEigenvalue
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (μ : ℂ) (h_not : ¬ T.HasEigenvalue μ) :
    T.maxGenEigenspace μ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  simp only [Submodule.mem_bot]
  by_contra hv_ne
  have ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T μ v).mp hv
  -- Find the least `k` such that `(T - μ • 1) ^ k v = 0`.
  have h_ex : ∃ n : ℕ, ((T - algebraMap ℂ (Module.End ℂ V) μ) ^ n) v = 0 := ⟨k, hk⟩
  classical
  let m := Nat.find h_ex
  have hm_zero : ((T - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v = 0 := Nat.find_spec h_ex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, pow_zero] at hm_zero
    exact hv_ne hm_zero
  let w := ((T - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1)) v
  have hw_ne : w ≠ 0 := by
    have h_lt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
    exact Nat.find_min h_ex h_lt
  have hw_eig : w ∈ T.eigenspace μ := by
    rw [Module.End.mem_eigenspace_iff]
    have h_step : (T - algebraMap ℂ (Module.End ℂ V) μ) w = 0 := by
      have : (T - algebraMap ℂ (Module.End ℂ V) μ) w =
          ((T - algebraMap ℂ (Module.End ℂ V) μ) ^ m) v := by
        dsimp [w]
        have h_pow : (T - algebraMap ℂ (Module.End ℂ V) μ) ^ m =
            (T - algebraMap ℂ (Module.End ℂ V) μ) *
              (T - algebraMap ℂ (Module.End ℂ V) μ) ^ (m - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [h_pow, mul_apply_eq_comp]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [this, hm_zero]
    rw [LinearMap.sub_apply, sub_eq_zero] at h_step
    simpa [Algebra.algebraMap_eq_smul_one] using h_step
  exact h_not (Module.End.hasEigenvalue_iff.mpr fun h_bot => hw_ne (by
    rw [h_bot] at hw_eig
    exact hw_eig))

-- Zone 3: Primary Target Theorems
/--
Part 1: For a finite-dimensional complex vector space `V` and a linear operator
`T : Module.End ℂ V`, the sum of the algebraic multiplicities `finrank ℂ (T.maxGenEigenspace μ)`
over the finite set `s` of distinct eigenvalues of `T` equals `finrank ℂ V`.
-/
theorem sum_of_algebraic_multiplicities_eq_finrank
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (s : Finset ℂ)
    (h_eigs : ∀ μ : ℂ, μ ∈ s ↔ T.HasEigenvalue μ) :
    ∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) = Module.finrank ℂ V := by
  classical
  -- Milestone 1: The family of maximal generalized eigenspaces is independent.
  have h_ind : iSupIndep T.maxGenEigenspace :=
    Module.End.independent_maxGenEigenspace T
  -- Milestone 2: On a finite-dimensional complex vector space, their supremum is `⊤`.
  have h_sup : (⨆ μ ∈ s, T.maxGenEigenspace μ : Submodule ℂ V) = ⊤ := by
    have h_all : (⨆ μ : ℂ, T.maxGenEigenspace μ) = ⊤ :=
      Module.End.iSup_maxGenEigenspace_eq_top T
    rw [← h_all]
    apply le_antisymm
    · exact iSup₂_le fun μ _ => le_iSup (fun μ : ℂ => T.maxGenEigenspace μ) μ
    · refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ s
      · exact le_iSup₂ (f := fun μ _ => T.maxGenEigenspace μ) μ hμ
      · have h_not_eig : ¬ T.HasEigenvalue μ := fun h => hμ ((h_eigs μ).mpr h)
        rw [maxGenEigenspace_eq_bot_of_not_hasEigenvalue T μ h_not_eig]
        exact bot_le
  -- Milestone 3: Apply additivity of `finrank` over an independent family.
  calc
    ∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ)
        = Module.finrank ℂ (⨆ μ ∈ s, T.maxGenEigenspace μ : Submodule ℂ V) :=
          (finrank_iSup_eq_sum_of_independent s T.maxGenEigenspace h_ind).symm
    _ = Module.finrank ℂ (⊤ : Submodule ℂ V) := by rw [h_sup]
    _ = Module.finrank ℂ V := finrank_top ℂ V

/--
Part 2: Under the same hypotheses, the sum of geometric multiplicities equals `finrank ℂ V`
if and only if the geometric multiplicity equals the algebraic multiplicity for every
eigenvalue `μ ∈ s`.
-/
theorem sum_of_geometric_multiplicities_eq_finrank_iff
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (s : Finset ℂ)
    (h_eigs : ∀ μ : ℂ, μ ∈ s ↔ T.HasEigenvalue μ) :
    (∑ μ ∈ s, Module.finrank ℂ (T.eigenspace μ) = Module.finrank ℂ V) ↔
      ∀ μ ∈ s, Module.finrank ℂ (T.eigenspace μ) = Module.finrank ℂ (T.maxGenEigenspace μ) := by
  -- Milestone 1: Rewrite `finrank ℂ V` using Part 1.
  have h_sum_alg : ∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) = Module.finrank ℂ V :=
    sum_of_algebraic_multiplicities_eq_finrank T s h_eigs
  rw [← h_sum_alg]
  -- Milestone 2: For each eigenvalue, `E(μ, T) ≤ G(μ, T)`, hence `m_g(μ, T) ≤ m_a(μ, T)`.
  have h_le : ∀ μ ∈ s,
      Module.finrank ℂ (T.eigenspace μ) ≤ Module.finrank ℂ (T.maxGenEigenspace μ) :=
    fun _ _ => Submodule.finrank_mono Module.End.eigenspace_le_maxGenEigenspace
  -- Milestone 3: Equality of sums of bounded natural numbers holds iff termwise equality holds.
  constructor
  · intro h_eq μ hμ
    exact (Finset.sum_eq_sum_iff_of_le h_le).mp h_eq μ hμ
  · intro h_forall
    exact Finset.sum_congr rfl h_forall

-- Zone 4: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `sum_of_algebraic_multiplicities_eq_finrank` are jointly
satisfiable by a non-trivial operator on `Fin 3 → ℂ` with distinct eigenvalues `1` and `2`,
where `1` has a strict gap between geometric multiplicity `1` and algebraic multiplicity `2`.
-/
lemma sum_of_algebraic_multiplicities_witness :
    ∃ (T : Module.End ℂ (Fin 3 → ℂ)) (s : Finset ℂ),
      (∀ μ : ℂ, μ ∈ s ↔ T.HasEigenvalue μ) ∧
      s.Nonempty ∧
      ∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) = 3 := by
  let T : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun x => ![x 0 + x 1, x 1, 2 * x 2]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have h_eigs : ∀ μ : ℂ, μ ∈ ({1, 2} : Finset ℂ) ↔ T.HasEigenvalue μ := by
    intro μ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
        refine ⟨![1, 0, 0], ?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          ext i; fin_cases i <;> simp [T]
        · intro h
          have := congr_fun h 0
          norm_num at this
      · rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
        refine ⟨![0, 0, 1], ?_, ?_⟩
        · rw [Module.End.mem_eigenspace_iff]
          ext i; fin_cases i <;> simp [T]
        · intro h
          have := congr_fun h 2
          norm_num at this
    · intro h
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at h
      obtain ⟨v, hv_mem, hv_ne⟩ := h
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have h0 : v 0 + v 1 = μ * v 0 := by simpa [T] using congr_fun hv_mem 0
      have h1 : v 1 = μ * v 1 := by simpa [T] using congr_fun hv_mem 1
      have h2 : 2 * v 2 = μ * v 2 := by simpa [T] using congr_fun hv_mem 2
      by_contra h_not
      push Not at h_not
      have hv1 : v 1 = 0 := by
        have : (1 - μ) * v 1 = 0 := by linear_combination h1
        rcases mul_eq_zero.mp this with h_eq | hv1
        · exact absurd (by linear_combination -h_eq) h_not.1
        · exact hv1
      have hv0 : v 0 = 0 := by
        rw [hv1, add_zero] at h0
        have : (1 - μ) * v 0 = 0 := by linear_combination h0
        rcases mul_eq_zero.mp this with h_eq | hv0
        · exact absurd (by linear_combination -h_eq) h_not.1
        · exact hv0
      have hv2 : v 2 = 0 := by
        have : (2 - μ) * v 2 = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h_eq | hv2
        · exact absurd (by linear_combination -h_eq) h_not.2
        · exact hv2
      apply hv_ne
      ext i; fin_cases i <;> assumption
  refine ⟨T, {1, 2}, h_eigs, by simp, ?_⟩
  have h_sum := sum_of_algebraic_multiplicities_eq_finrank T {1, 2} h_eigs
  rw [h_sum]
  simp

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.sum_of_algebraic_multiplicities_eq_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_algebraic_multiplicities_eq_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.sum_of_geometric_multiplicities_eq_finrank_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_geometric_multiplicities_eq_finrank_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.sum_of_algebraic_multiplicities_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_algebraic_multiplicities_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
