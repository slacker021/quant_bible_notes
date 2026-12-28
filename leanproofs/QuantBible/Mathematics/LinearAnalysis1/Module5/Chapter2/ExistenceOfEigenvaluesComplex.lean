-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 - The Minimal Polynomial
# Target: Theorem: Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces
# Markdown Proof:
  [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.19
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V]`, `[Module ℂ V]`, `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Every complex-linear operator on a finite-dimensional nonzero complex vector
space admits at least one eigenvalue and a corresponding nonzero eigenvector.
-/
theorem exists_eigenvalue_complex
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 1 ≤ Module.finrank ℂ V)
    (T : V →ₗ[ℂ] V) :
    ∃ (μ : ℂ) (w : V), w ≠ 0 ∧ T w = μ • w := by
  classical
  -- Step 1: Construct a minimal-degree annihilating polynomial for a nonzero vector.
  have h_finrank_ne : Module.finrank ℂ V ≠ 0 := by omega
  have h_nontrivial : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  set n := Module.finrank ℂ V
  let iter : Fin (n + 1) → V := fun i => (T ^ (i : ℕ)) v
  have h_not_linind : ¬ LinearIndependent ℂ iter := by
    intro h_linind
    have h_card_le : Fintype.card (Fin (n + 1)) ≤ Module.finrank ℂ V :=
      h_linind.fintype_card_le_finrank
    simp [n] at h_card_le
  rw [Fintype.linearIndependent_iff] at h_not_linind
  push Not at h_not_linind
  obtain ⟨g, h_sum_zero, i₀, hgi₀⟩ := h_not_linind
  let q : Polynomial ℂ :=
    ∑ i : Fin (n + 1), Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
  have hq_ann : (Polynomial.aeval T q) v = 0 := by
    simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      LinearMap.sum_apply]
    have h_eq :
        ∑ i : Fin (n + 1),
          ((algebraMap ℂ (V →ₗ[ℂ] V)) (g i) * T ^ (i : ℕ)) v =
        ∑ i : Fin (n + 1), g i • iter i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [iter, Module.algebraMap_end_apply]
    rw [h_eq, h_sum_zero]
  have hq_deg : 1 ≤ q.natDegree := by
    by_contra h_lt
    push Not at h_lt
    have hq_deg_zero : q.natDegree = 0 := by omega
    have hg_zero_pos : ∀ i : Fin (n + 1), 1 ≤ (i : ℕ) → g i = 0 := by
      intro i hi
      have h_coeff : q.coeff (i : ℕ) = g i := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        rw [Finset.sum_eq_single i]
        · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hji
          have h_ne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h_ne]
        · intro h_abs
          exact False.elim (h_abs (Finset.mem_univ i))
      rw [← h_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_single : g ⟨0, by omega⟩ • v = 0 := by
      have h_eq := h_sum_zero
      rw [Finset.sum_eq_single ⟨0, by omega⟩] at h_eq
      · simpa [iter] using h_eq
      · intro j _ hj
        have hj_pos : 1 ≤ (j : ℕ) := by
          have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          omega
        simp [hg_zero_pos j hj_pos]
      · intro h_abs
        exact False.elim (h_abs (Finset.mem_univ _))
    have hg0 : g ⟨0, by omega⟩ = 0 := by
      exact (smul_eq_zero.mp h_single).resolve_right hv
    by_cases hi0 : (i₀ : ℕ) = 0
    · have : i₀ = ⟨0, by omega⟩ := Fin.ext hi0
      rw [this] at hgi₀
      exact hgi₀ hg0
    · exact hgi₀ (hg_zero_pos i₀ (by omega))
  have hq_ne : q ≠ 0 := by
    intro h_zero
    rw [h_zero, Polynomial.natDegree_zero] at hq_deg
    omega
  -- Apply well-ordering to the degrees of nonzero annihilating polynomials of degree at least 1.
  let P : ℕ → Prop := fun m =>
    1 ≤ m ∧ ∃ r : Polynomial ℂ, r ≠ 0 ∧ r.natDegree = m ∧ (Polynomial.aeval T r) v = 0
  have h_exists_m : ∃ m, P m := ⟨q.natDegree, hq_deg, q, hq_ne, rfl, hq_ann⟩
  let m := Nat.find h_exists_m
  obtain ⟨hm_ge_one, p, hp_ne, hp_deg, hp_ann⟩ := Nat.find_spec h_exists_m
  have hm_min : ∀ k, P k → m ≤ k := fun k hk => Nat.find_min' h_exists_m hk
  -- Step 2: Factor out a complex zero via the Fundamental Theorem of Algebra.
  have hp_pos_deg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le Nat.zero_lt_one (hp_deg ▸ hm_ge_one))
  obtain ⟨μ, hμ_root⟩ := Complex.exists_root hp_pos_deg
  have h_dvd : (Polynomial.X - Polynomial.C μ) ∣ p :=
    Polynomial.dvd_iff_isRoot.mpr hμ_root
  obtain ⟨s, hp_fac⟩ := h_dvd
  have hs_ne : s ≠ 0 := by
    intro h_zero
    rw [h_zero, mul_zero] at hp_fac
    exact hp_ne hp_fac
  have hs_deg : s.natDegree = m - 1 := by
    have h_lin_ne : (Polynomial.X - Polynomial.C μ) ≠ 0 := Polynomial.X_sub_C_ne_zero μ
    have h_deg_mul : p.natDegree = (Polynomial.X - Polynomial.C μ).natDegree + s.natDegree := by
      rw [hp_fac, Polynomial.natDegree_mul h_lin_ne hs_ne]
    rw [Polynomial.natDegree_X_sub_C, hp_deg] at h_deg_mul
    omega
  -- Step 3: Exhibit an eigenvector for `μ`.
  let w : V := (Polynomial.aeval T s) v
  have h_eig_eq : T w = μ • w := by
    have h_eval : (Polynomial.aeval T ((Polynomial.X - Polynomial.C μ) * s)) v = 0 := by
      rw [← hp_fac]
      exact hp_ann
    rw [map_mul, mul_apply_eq_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply] at h_eval
    exact sub_eq_zero.mp h_eval
  have hw_ne : w ≠ 0 := by
    by_cases hm1 : m = 1
    · have hs_deg_zero : s.natDegree = 0 := by omega
      have hs_eq_C : s = Polynomial.C (s.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hs_deg_zero
      have hc_ne : s.coeff 0 ≠ 0 := by
        intro hc0
        exact hs_ne (by rw [hs_eq_C, hc0, map_zero])
      have hw_eq : w = s.coeff 0 • v := by
        change (Polynomial.aeval T s) v = s.coeff 0 • v
        conv_lhs => rw [hs_eq_C]
        rw [Polynomial.aeval_C, Module.algebraMap_end_apply]
      rw [hw_eq]
      exact smul_ne_zero hc_ne hv
    · have hs_deg_pos : 1 ≤ s.natDegree := by omega
      intro hw_zero
      have h_le : m ≤ s.natDegree := hm_min s.natDegree ⟨hs_deg_pos, s, hs_ne, rfl, hw_zero⟩
      omega
  exact ⟨μ, w, hw_ne, h_eig_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `exists_eigenvalue_complex` are jointly
satisfiable by the identity operator on `ℂ`, which is one-dimensional and
admits eigenvalue `1`.
-/
lemma exists_eigenvalue_complex_witness :
    1 ≤ Module.finrank ℂ ℂ ∧
    ∃ (T : ℂ →ₗ[ℂ] ℂ) (μ : ℂ) (w : ℂ), w ≠ 0 ∧ T w = μ • w := by
  refine ⟨by simp, LinearMap.id, 1, 1, one_ne_zero, by simp⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eigenvalue_complex

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eigenvalue_complex_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
