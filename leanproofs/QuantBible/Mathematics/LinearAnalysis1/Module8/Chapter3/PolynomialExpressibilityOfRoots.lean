-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces / Chapter 3
# Target: Polynomial Expressibility and Commutativity of Constructed Operator Roots
# Markdown Proof:
  [[Proof of Polynomial Expressibility and Commutativity of Constructed Operator Roots]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 8
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses:
  `[AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]`.
  The expression `aeval T P` represents operator polynomial evaluation P(T).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3

open Polynomial Module.End

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that linear factors corresponding to distinct complex scalars are coprime.
-/
private lemma isCoprime_X_sub_C_of_ne {α β : ℂ} (h : α ≠ β) :
    IsCoprime (X - C α : ℂ[X]) (X - C β) := by
  have hsub : β - α ≠ 0 := sub_ne_zero.mpr h.symm
  refine ⟨C (β - α)⁻¹, -C (β - α)⁻¹, ?_⟩
  calc
    C (β - α)⁻¹ * (X - C α) + -C (β - α)⁻¹ * (X - C β)
        = C (β - α)⁻¹ * C (β - α) := by
          simp only [map_sub]
          ring
    _ = C ((β - α)⁻¹ * (β - α)) := by rw [← map_mul]
    _ = C 1 := by rw [inv_mul_cancel₀ hsub]
    _ = 1 := map_one C

/--
Verifies that an operator polynomial vanishes on a generalized eigenspace when the corresponding
shifted linear factor power divides the polynomial.
-/
private lemma aeval_apply_eq_zero_of_dvd_genEigenspace
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (μ : ℂ) (d : ℕ) (p : ℂ[X])
    (hdvd : (X - C μ) ^ d ∣ p)
    {v : V} (hv : v ∈ genEigenspace T μ d) :
    (aeval T p) v = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rw [mul_comm, map_mul, mul_apply_eq_comp]
  have hshift : (aeval T ((X - C μ) ^ d)) v = 0 := by
    have hmap : aeval T ((X - C μ) ^ d) = (T - μ • 1) ^ d := by
      simp [map_pow, map_sub, Algebra.smul_def]
    rw [hmap]
    exact mem_genEigenspace_nat.mp hv
  rw [hshift, map_zero]

/--
Establishes that every linear operator commuting with `T` also commutes with any power of `T`.
-/
private lemma commute_pow_of_commute
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R T : Module.End ℂ V} (hRT : Commute R T) (r : ℕ) :
    Commute R (T ^ r) :=
  hRT.pow_right r

-- Zone 5: Primary Target Theorems

section Proposition1

/--
Proposition 1: Let `V` be a finite-dimensional complex vector space, `T ∈ L(V)` an invertible
operator (equivalently, `0` is not an eigenvalue of `T`), and `S ∈ L(V)` an operator that agrees
on each generalized eigenspace `maxGenEigenspace T μ` with a polynomial `q_μ(T)`. Then there
exists a polynomial `P ∈ ℂ[X]` such that `P.eval 0 = 0` and `aeval T P = S`.
-/
theorem polynomial_expressibility_of_constructed_root
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T S : Module.End ℂ V)
    (h_inv : ∀ μ : ℂ, T.HasEigenvalue μ → μ ≠ 0)
    (h_local : ∀ μ : ℂ, T.HasEigenvalue μ →
      ∃ q : ℂ[X], ∀ v ∈ maxGenEigenspace T μ, (aeval T q) v = S v) :
    ∃ P : ℂ[X], P.eval 0 = 0 ∧ aeval T P = S := by
  classical
  -- Milestone 1: Handle the zero-dimensional space separately.
  by_cases hV : Subsingleton V
  · refine ⟨0, eval_zero, ?_⟩
    ext v
    exact Subsingleton.elim _ _
  -- Milestone 2: Obtain the finite set of eigenvalues of `T`.
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
  let s : Finset ℂ := {μ ∈ T.charpoly.roots.toFinset | T.HasEigenvalue μ}
  have hs_mem : ∀ μ : ℂ, μ ∈ s ↔ T.HasEigenvalue μ := by
    intro μ
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · exact And.right
    · intro hμ
      refine ⟨?_, hμ⟩
      have hroot : IsRoot T.charpoly μ := by
        obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
        have hv : T v = μ • v := by
          rw [mem_eigenspace_iff] at hv_mem
          exact hv_mem
        have haeval : ∀ p : ℂ[X], (aeval T p) v = (p.eval μ) • v := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
          | monomial k c =>
            have hpow : (T ^ k) v = (μ ^ k) • v := by
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ', mul_apply_eq_comp, ihk, map_smul, hv, smul_smul, pow_succ]
            simp [aeval_monomial, eval_monomial, hpow, smul_smul, mul_comm]
        have hch : (aeval T T.charpoly) v = 0 := by
          rw [LinearMap.aeval_self_charpoly T]
          rfl
        rw [haeval] at hch
        exact (smul_eq_zero.mp hch).resolve_right hv0
      exact (mem_roots T.charpoly_monic.ne_zero).mpr hroot
  -- Milestone 3: Uniform nilpotency exponent `n = finrank ℂ V`.
  let n : ℕ := Module.finrank ℂ V
  have h_gen_eq : ∀ μ : ℂ, maxGenEigenspace T μ = genEigenspace T μ n := by
    intro μ
    exact maxGenEigenspace_eq_genEigenspace_finrank T μ
  -- Milestone 4: Choose local polynomials `q μ` on each generalized eigenspace.
  choose q hq using fun (μ : ℂ) (hμ : μ ∈ s) => h_local μ ((hs_mem μ).mp hμ)
  let qExt : ℂ → ℂ[X] := fun μ => if hμ : μ ∈ s then q μ hμ else 0
  -- Milestone 5: Construct spectral projection polynomials `e μ` via Bezout's identity.
  let f : ℂ → ℂ[X] := fun μ => (X - C μ) ^ n
  let g : ℂ → ℂ[X] := fun μ => ∏ ν ∈ s.erase μ, (X - C ν) ^ n
  have h_coprime : ∀ μ ∈ s, IsCoprime (f μ) (g μ) := by
    intro μ _
    refine IsCoprime.prod_right fun ν hν => ?_
    have hne : μ ≠ ν := (Finset.ne_of_mem_erase hν).symm
    exact (isCoprime_X_sub_C_of_ne hne).pow
  choose a b hab using fun (μ : ℂ) (hμ : μ ∈ s) => h_coprime μ hμ
  let e : ℂ → ℂ[X] := fun μ => if hμ : μ ∈ s then b μ hμ * g μ else 0
  -- Milestone 6: Define `P₀ = ∑ μ ∈ s, qExt μ * e μ` and verify `aeval T P₀ = S`.
  let P₀ : ℂ[X] := ∑ μ ∈ s, qExt μ * e μ
  have h_e_self : ∀ (ν : ℂ) (hν : ν ∈ s) (v : V),
      v ∈ maxGenEigenspace T ν → (aeval T (e ν)) v = v := by
    intro ν hν v hv
    have hv' : v ∈ genEigenspace T ν n := by rwa [← h_gen_eq ν]
    have hbez : e ν = 1 - a ν hν * f ν := by
      simp only [e, dite_eq_left hν]
      have h := hab ν hν
      linear_combination h
    rw [hbez, map_sub, map_one, map_mul, LinearMap.sub_apply, one_apply_eq_self,
      mul_apply_eq_comp]
    have hfv : (aeval T (f ν)) v = 0 :=
      aeval_apply_eq_zero_of_dvd_genEigenspace T ν n (f ν) dvd_rfl hv'
    rw [hfv, map_zero, sub_zero]
  have h_e_other : ∀ (μ ν : ℂ), μ ∈ s → ν ∈ s → μ ≠ ν → ∀ (v : V),
      v ∈ maxGenEigenspace T ν → (aeval T (e μ)) v = 0 := by
    intro μ ν hμ hν hne v hv
    have hv' : v ∈ genEigenspace T ν n := by rwa [← h_gen_eq ν]
    have hmem : ν ∈ s.erase μ := Finset.mem_erase.mpr ⟨hne.symm, hν⟩
    have hdvd_g : (X - C ν) ^ n ∣ g μ := Finset.dvd_prod_of_mem _ hmem
    have hdvd_e : (X - C ν) ^ n ∣ e μ := by
      simp only [e, dite_eq_left hμ]
      exact dvd_mul_of_dvd_right hdvd_g _
    exact aeval_apply_eq_zero_of_dvd_genEigenspace T ν n (e μ) hdvd_e hv'
  have h_P0_on : ∀ ν ∈ s, ∀ v ∈ maxGenEigenspace T ν, (aeval T P₀) v = S v := by
    intro ν hν v hv
    simp only [P₀, map_sum, LinearMap.sum_apply, map_mul, mul_apply_eq_comp]
    rw [Finset.sum_eq_single ν]
    · rw [h_e_self ν hν v hv]
      simp only [qExt, dite_eq_left hν]
      exact hq ν hν v hv
    · intro μ hμ hne
      rw [h_e_other μ ν hμ hν hne v hv, map_zero]
    · intro hnot
      exact absurd hν hnot
  have h_sup_top : ⨆ ν ∈ s, maxGenEigenspace T ν = ⊤ := by
    rw [← iSup_maxGenEigenspace_eq_top T]
    apply le_antisymm
    · exact iSup₂_le fun ν _ => le_iSup (fun μ => maxGenEigenspace T μ) ν
    · refine iSup_le fun ν => ?_
      by_cases hν : T.HasEigenvalue ν
      · exact le_iSup₂_of_le ν ((hs_mem ν).mpr hν) le_rfl
      · have hbot : maxGenEigenspace T ν = ⊥ := by
          by_contra hne
          obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          rw [h_gen_eq ν, mem_genEigenspace_nat, LinearMap.mem_ker] at hv
          have hex : ∀ m : ℕ, ((T - ν • 1) ^ m) v = 0 →
              ∃ w : V, w ≠ 0 ∧ (T - ν • 1) w = 0 := by
            intro m hm
            induction m with
            | zero =>
              simp only [pow_zero, one_apply_eq_self] at hm
              exact absurd hm hv0
            | succ m ihm =>
              by_cases hm0 : ((T - ν • 1) ^ m) v = 0
              · exact ihm hm0
              · refine ⟨((T - ν • 1) ^ m) v, hm0, ?_⟩
                rwa [pow_succ', mul_apply_eq_comp] at hm
          obtain ⟨w, hw0, hw⟩ := hex n hv
          apply hν
          rw [Module.End.hasEigenvalue_iff]
          intro hbot_eig
          have hw_mem : w ∈ T.eigenspace ν := by
            rw [mem_eigenspace_iff]
            rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hw
            exact hw
          rw [hbot_eig, Submodule.mem_bot] at hw_mem
          exact hw0 hw_mem
        rw [hbot]
        exact bot_le
  have h_P0_eq : aeval T P₀ = S := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ ν ∈ s, maxGenEigenspace T ν := by
      rw [h_sup_top]
      exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem ν w hw =>
      by_cases hν : ν ∈ s
      · exact h_P0_on ν hν w (by
          have : ⨆ (_ : ν ∈ s), maxGenEigenspace T ν = maxGenEigenspace T ν := by
            simp [hν]
          rwa [← this])
      · have : ⨆ (_ : ν ∈ s), maxGenEigenspace T ν = ⊥ := by simp [hν]
        rw [this, Submodule.mem_bot] at hw
        simp [hw]
    | zero => simp
    | add w₁ w₂ _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  -- Milestone 7: Subtract a suitable multiple of `h = ∏ μ ∈ s, (X - C μ)^n` so `P(0) = 0`.
  let h : ℂ[X] := ∏ μ ∈ s, (X - C μ) ^ n
  have h_eval_zero_ne : h.eval 0 ≠ 0 := by
    simp only [h, eval_prod, eval_pow, eval_sub, eval_X, eval_C, zero_sub]
    refine Finset.prod_ne_zero_iff.mpr fun μ hμ => ?_
    exact pow_ne_zero n (neg_ne_zero.mpr (h_inv μ ((hs_mem μ).mp hμ)))
  have h_hT_eq_zero : aeval T h = 0 := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ ν ∈ s, maxGenEigenspace T ν := by
      rw [h_sup_top]
      exact Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem ν w hw =>
      by_cases hν : ν ∈ s
      · have hw' : w ∈ maxGenEigenspace T ν := by
          have : ⨆ (_ : ν ∈ s), maxGenEigenspace T ν = maxGenEigenspace T ν := by
            simp [hν]
          rwa [← this]
        have hw'' : w ∈ genEigenspace T ν n := by rwa [← h_gen_eq ν]
        exact aeval_apply_eq_zero_of_dvd_genEigenspace T ν n h
          (Finset.dvd_prod_of_mem _ hν) hw''
      · have : ⨆ (_ : ν ∈ s), maxGenEigenspace T ν = ⊥ := by simp [hν]
        rw [this, Submodule.mem_bot] at hw
        simp [hw]
    | zero => simp
    | add w₁ w₂ _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  let P : ℂ[X] := P₀ - C (P₀.eval 0 / h.eval 0) * h
  refine ⟨P, ?_, ?_⟩
  · simp only [P, eval_sub, eval_mul, eval_C]
    field_simp [h_eval_zero_ne]
    ring
  · simp only [P, map_sub, map_mul, h_P0_eq, h_hT_eq_zero, mul_zero, sub_zero]

/--
Certifies that the hypotheses of `polynomial_expressibility_of_constructed_root` are jointly
satisfiable by a non-degenerate operator on `ℂ` (scaling by `4`, with square root scaling by `2`).
-/
lemma polynomial_expressibility_of_constructed_root_witness :
    ∃ (T S : Module.End ℂ ℂ),
      T ≠ 0 ∧
      S ≠ 0 ∧
      (∀ μ : ℂ, T.HasEigenvalue μ → μ ≠ 0) ∧
      (∀ μ : ℂ, T.HasEigenvalue μ →
        ∃ q : ℂ[X], ∀ v ∈ maxGenEigenspace T μ, (aeval T q) v = S v) := by
  let T : Module.End ℂ ℂ := (4 : ℂ) • LinearMap.id
  let S : Module.End ℂ ℂ := (2 : ℂ) • LinearMap.id
  refine ⟨T, S, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := LinearMap.congr_fun h0 1
    simp [T] at this
  · intro h0
    have := LinearMap.congr_fun h0 1
    simp [S] at this
  · intro μ hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    intro hμ0
    subst hμ0
    apply hμ
    ext v
    simp [T, eigenspace]
  · intro μ _
    refine ⟨C (2 : ℂ), fun v _ => ?_⟩
    simp [S, Algebra.smul_def]

end Proposition1

section Proposition2

/--
Proposition 2 (Commutativity and Subspace Invariance): If `S = aeval T P` for some polynomial
`P ∈ ℂ[X]`, then every operator `R ∈ L(V)` commuting with `T` commutes with `S` (in particular,
`T` commutes with `S`), and every `T`-invariant subspace `U ≤ V` is `S`-invariant.
-/
theorem commutativity_and_invariance_of_polynomial_operator
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T S : Module.End ℂ V)
    (h_poly : ∃ P : ℂ[X], aeval T P = S) :
    (∀ R : Module.End ℂ V, Commute R T → Commute R S) ∧
    Commute T S ∧
    (∀ U : Submodule ℂ V, U.map T ≤ U → U.map S ≤ U) := by
  rcases h_poly with ⟨P, rfl⟩
  -- Milestone 1: Commutativity with every operator commuting with `T`.
  have h_comm : ∀ R : Module.End ℂ V, Commute R T → Commute R (aeval T P) := by
    intro R hRT
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      exact ihp.add_right ihq
    | monomial k c =>
      rw [aeval_monomial]
      have hpow : Commute R (T ^ k) := commute_pow_of_commute hRT k
      have hscalar : Commute R (algebraMap ℂ (Module.End ℂ V) c) :=
        (Algebra.commutes c R).symm
      exact hscalar.mul_right hpow
  -- Milestone 2: Specialization `R := T`.
  have h_comm_T : Commute T (aeval T P) := h_comm T (Commute.refl T)
  -- Milestone 3: Preservation of every `T`-invariant subspace.
  have h_inv : ∀ U : Submodule ℂ V, U.map T ≤ U → U.map (aeval T P) ≤ U := by
    clear h_comm h_comm_T
    intro U hU
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add]
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact U.add_mem (ihp ⟨x, hx, rfl⟩) (ihq ⟨x, hx, rfl⟩)
    | monomial k c =>
      rw [aeval_monomial]
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hpow_mem : (T ^ k) x ∈ U := by
        induction k with
        | zero => simpa using hx
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp]
          exact hU ⟨(T ^ k) x, ihk, rfl⟩
      simpa [Algebra.smul_def] using U.smul_mem c hpow_mem
  exact ⟨h_comm, h_comm_T, h_inv⟩

/--
Certifies that the hypothesis of `commutativity_and_invariance_of_polynomial_operator` is
satisfiable by a non-zero polynomial operator on `ℂ`.
-/
lemma commutativity_and_invariance_of_polynomial_operator_witness :
    ∃ (T S : Module.End ℂ ℂ),
      T ≠ 0 ∧ S ≠ 0 ∧ (∃ P : ℂ[X], aeval T P = S) := by
  let T : Module.End ℂ ℂ := (4 : ℂ) • LinearMap.id
  let S : Module.End ℂ ℂ := (2 : ℂ) • LinearMap.id
  refine ⟨T, S, ?_, ?_, ⟨C (2 : ℂ), ?_⟩⟩
  · intro h0
    have := LinearMap.congr_fun h0 1
    simp [T] at this
  · intro h0
    have := LinearMap.congr_fun h0 1
    simp [S] at this
  · ext
    simp [S, Algebra.smul_def]

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.polynomial_expressibility_of_constructed_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_expressibility_of_constructed_root

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.polynomial_expressibility_of_constructed_root_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_expressibility_of_constructed_root_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.commutativity_and_invariance_of_polynomial_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutativity_and_invariance_of_polynomial_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.commutativity_and_invariance_of_polynomial_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutativity_and_invariance_of_polynomial_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3
