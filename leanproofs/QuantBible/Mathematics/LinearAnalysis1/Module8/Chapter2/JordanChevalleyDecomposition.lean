-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Nilpotent.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Theorem: Jordan-Chevalley Additive Decomposition
# Markdown Proof: [[Proof of Jordan-Chevalley Additive Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8
  (ISBN: 978-3-031-41025-3); see also Humphreys, *Introduction to Lie Algebras and
  Representation Theory*, Section 4.2.
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is `ℂ`, the generalized eigenspace `G(λ, T)` is represented by
  Mathlib's canonical `Module.End.maxGenEigenspace T lam`, the eigenspace `E(λ, D)` by
  `Module.End.eigenspace D lam`, and diagonalizability of `D` by the canonical
  equivalent condition `(⨆ lam : ℂ, D.eigenspace lam) = ⊤`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 3: Private Algebraic Helper Lemmas
/--
Inducts over a spanning supremum of submodules `(⨆ i, p i) = ⊤`.
-/
private lemma mem_iSup_induction_of_eq_top
    {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ι → Submodule ℂ V)
    (h_top : (⨆ i, p i) = ⊤)
    (motive : V → Prop)
    (v : V)
    (h_mem : ∀ i, ∀ x ∈ p i, motive x)
    (h_zero : motive 0)
    (h_add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive v := by
  have hv : v ∈ (⨆ i, p i) := by rw [h_top]; trivial
  exact Submodule.iSup_induction (p := p) (motive := motive) hv h_mem h_zero h_add

/--
Extracts the vanishing of every summand from a zero sum over an independent
family of submodules.
-/
private lemma eq_zero_of_sum_eq_zero_of_iSupIndep
    {V ι : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq ι]
    {p : ι → Submodule ℂ V}
    (h_indep : iSupIndep p)
    {s : Finset ι} {f : ι → V}
    (hf : ∀ i ∈ s, f i ∈ p i)
    (hsum : ∑ i ∈ s, f i = 0) :
    ∀ i ∈ s, f i = 0 := by
  intro i hi
  have h_disj : Disjoint (p i) (⨆ j ≠ i, p j) := h_indep i
  have h_neg_mem : -f i ∈ (⨆ j ≠ i, p j) := by
    have h_eq : ∑ j ∈ s.erase i, f j = -f i := by
      have := Finset.add_sum_erase s f hi
      rw [hsum] at this
      exact eq_neg_of_add_eq_zero_right this
    rw [← h_eq]
    apply Submodule.sum_mem
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji (hf j hjs))
  have h_mem_inf : f i ∈ p i ⊓ (⨆ j ≠ i, p j) :=
    ⟨hf i hi, by simpa using Submodule.neg_mem _ h_neg_mem⟩
  rw [h_disj.eq_bot, Submodule.mem_bot] at h_mem_inf
  exact h_mem_inf

/--
Builds the canonical linear equivalence `⨁ i, p i ≃ₗ[ℂ] V` from `iSupIndep p`
and `(⨆ i, p i) = ⊤`.
-/
private noncomputable def directSumEquivOfIndepTop
    {V ι : Type*} [AddCommGroup V] [Module ℂ V] [DecidableEq ι]
    (p : ι → Submodule ℂ V)
    (h_indep : iSupIndep p)
    (h_top : (⨆ i, p i) = ⊤) :
    DirectSum ι (fun i => p i) ≃ₗ[ℂ] V := by
  classical
  refine LinearEquiv.ofBijective (DirectSum.coeLinearMap p) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    ext i
    by_cases hi : i ∈ x.support
    · have hsum : ∑ j ∈ x.support, ((x j : p j) : V) = 0 := by
        simpa [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] using hx
      exact eq_zero_of_sum_eq_zero_of_iSupIndep h_indep
        (fun j _ => (x j).property) hsum i hi
    · have h_z : x i = 0 := by
        by_contra hne
        exact hi ((DFinsupp.mem_support_toFun x i).mpr hne)
      simp [h_z]
  · intro v
    refine mem_iSup_induction_of_eq_top p h_top
      (fun w => ∃ x : DirectSum ι (fun i => p i), DirectSum.coeLinearMap p x = w) v
      (fun i w hw => ⟨DirectSum.lof ℂ ι (fun j => p j) i ⟨w, hw⟩, by simp⟩)
      ⟨0, map_zero _⟩
      (fun w₁ w₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)

/--
Establishes that an operator `D` satisfying `D v = lam • v` on each generalized
eigenspace `G(lam, T)` exists, is diagonalizable, and agrees with `T` up to a
commuting nilpotent operator `N = T - D`.
-/
private lemma exists_jordan_pair
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ∃ (D N : Module.End ℂ V),
      T = D + N ∧
      (⨆ lam : ℂ, D.eigenspace lam) = ⊤ ∧
      IsNilpotent N ∧
      D * N = N * D ∧
      (∀ lam : ℂ, ∀ v ∈ T.maxGenEigenspace lam, D v = lam • v) := by
  classical
  have h_sup : (⨆ lam : ℂ, T.maxGenEigenspace lam) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top T
  have h_indep : iSupIndep (fun lam : ℂ => T.maxGenEigenspace lam) :=
    Module.End.independent_maxGenEigenspace T
  let p : ℂ → Submodule ℂ V := fun lam => T.maxGenEigenspace lam
  let e : DirectSum ℂ (fun lam => p lam) ≃ₗ[ℂ] V :=
    directSumEquivOfIndepTop p h_indep h_sup
  let D_ds : DirectSum ℂ (fun lam => p lam) →ₗ[ℂ] DirectSum ℂ (fun lam => p lam) :=
    DirectSum.toModule ℂ ℂ _ (fun lam =>
      (DirectSum.lof ℂ ℂ (fun mu => p mu) lam).comp (lam • LinearMap.id))
  let D : Module.End ℂ V := e.toLinearMap.comp (D_ds.comp e.symm.toLinearMap)
  have h_D_action : ∀ (lam : ℂ) (v : V), v ∈ T.maxGenEigenspace lam → D v = lam • v := by
    intro lam v hv
    have h_e : e.symm v = DirectSum.lof ℂ ℂ (fun mu => p mu) lam ⟨v, hv⟩ := by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      symm
      change DirectSum.coeLinearMap p (DirectSum.lof ℂ ℂ (fun mu => p mu) lam ⟨v, hv⟩) = v
      simp
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h_e, D_ds,
      DirectSum.toModule_lof, LinearMap.smul_apply, LinearMap.id_apply]
    change DirectSum.coeLinearMap p
      (DirectSum.lof ℂ ℂ (fun mu => p mu) lam (lam • ⟨v, hv⟩)) = lam • v
    simp
  have h_D_diag : (⨆ lam : ℂ, D.eigenspace lam) = ⊤ := by
    rw [eq_top_iff, ← h_sup]
    apply iSup_mono
    intro lam v hv
    rw [Module.End.mem_eigenspace_iff]
    exact h_D_action lam v hv
  let N : Module.End ℂ V := T - D
  have h_T_eq : T = D + N := (add_sub_cancel D T).symm
  have h_DT : D * T = T * D := by
    ext v
    refine mem_iSup_induction_of_eq_top p h_sup
      (fun x => (D * T) x = (T * D) x) v ?_ (by simp)
      (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    intro lam x hx
    change D (T x) = T (D x)
    have hTx : T x ∈ T.maxGenEigenspace lam := by
      have := shifted_mapsTo_maxGenEigenspace T lam 0 x hx
      simpa using this
    rw [h_D_action lam (T x) hTx, h_D_action lam x hx, map_smul]
  have h_DN : D * N = N * D := by
    change D * (T - D) = (T - D) * D
    rw [mul_sub, sub_mul, h_DT]
  have h_N_nil : IsNilpotent N := by
    have h_pow_on : ∀ (lam : ℂ) (v : V), v ∈ T.maxGenEigenspace lam →
        ∀ k : ℕ, (N ^ k) v = ((T - lam • (1 : Module.End ℂ V)) ^ k) v := by
      intro lam v hv k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h_mem : ((T - lam • (1 : Module.End ℂ V)) ^ k) v ∈ T.maxGenEigenspace lam := by
          clear ih
          induction k with
          | zero => exact hv
          | succ m ihm =>
            rw [pow_succ']
            exact shifted_mapsTo_maxGenEigenspace T lam lam _ ihm
        rw [pow_succ', pow_succ']
        change N ((N ^ k) v) = (T - lam • (1 : Module.End ℂ V))
          (((T - lam • (1 : Module.End ℂ V)) ^ k) v)
        rw [ih]
        change T (((T - lam • (1 : Module.End ℂ V)) ^ k) v) -
            D (((T - lam • (1 : Module.End ℂ V)) ^ k) v) =
          T (((T - lam • (1 : Module.End ℂ V)) ^ k) v) -
            lam • ((T - lam • (1 : Module.End ℂ V)) ^ k) v
        rw [h_D_action lam _ h_mem]
    use Module.finrank ℂ V
    ext v
    refine mem_iSup_induction_of_eq_top p h_sup
      (fun x => (N ^ Module.finrank ℂ V) x = 0) v ?_ (by simp)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    intro lam x hx
    rw [h_pow_on lam x hx (Module.finrank ℂ V)]
    have h_le : T.maxGenEigenspace lam ≤ LinearMap.ker
        ((T - lam • (1 : Module.End ℂ V)) ^ Module.finrank ℂ V) := by
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank T lam]
      intro z hz
      exact (Module.End.mem_genEigenspace_nat).mp hz
    exact h_le hx
  exact ⟨D, N, h_T_eq, h_D_diag, h_N_nil, h_DN, h_D_action⟩

/--
Verifies that a diagonalizable nilpotent operator on a finite-dimensional complex
vector space must be zero.
-/
private lemma eq_zero_of_diag_of_nilpotent
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V)
    (h_diag : (⨆ lam : ℂ, A.eigenspace lam) = ⊤)
    (h_nil : IsNilpotent A) :
    A = 0 := by
  obtain ⟨k, hk⟩ := h_nil
  ext v
  refine mem_iSup_induction_of_eq_top (fun lam : ℂ => A.eigenspace lam) h_diag
    (fun x => A x = 0) v ?_ (by simp)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  intro lam x hx
  rw [Module.End.mem_eigenspace_iff] at hx
  have h_pow : ∀ m : ℕ, (A ^ m) x = lam ^ m • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ', mul_comm]
  have h_zero : lam ^ k • x = 0 := by
    rw [← h_pow k, hk]; rfl
  rcases smul_eq_zero.mp h_zero with h_lam | h_x
  · have : lam = 0 := eq_zero_of_pow_eq_zero h_lam
    rw [hx, this, zero_smul]
  · rw [hx, h_x, smul_zero]

/--
Extracts an eigenvector from a nonzero generalized eigenspace `G(lam, T)`,
showing `T.maxGenEigenspace lam ≠ ⊥ → T.HasEigenvalue lam`.
-/
private lemma hasEigenvalue_of_maxGenEigenspace_ne_bot
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (lam : ℂ)
    (hne : T.maxGenEigenspace lam ≠ ⊥) :
    T.HasEigenvalue lam := by
  rw [Module.End.hasEigenvalue_iff]
  intro h_bot
  apply hne
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h_nil := (restriction_shifted_nilpotent T lam).1
  obtain ⟨k, hk⟩ := h_nil
  by_contra hv_ne
  set N_l := (T - lam • (1 : Module.End ℂ V)).restrict
    (shifted_mapsTo_maxGenEigenspace T lam lam)
  have h_min : ∃ m : ℕ, (N_l ^ m) ⟨v, hv⟩ ≠ 0 ∧ (N_l ^ (m + 1)) ⟨v, hv⟩ = 0 := by
    have hk_v : (N_l ^ k) ⟨v, hv⟩ = 0 := by rw [hk]; rfl
    have h0_v : (N_l ^ 0) ⟨v, hv⟩ ≠ 0 := by
      intro h0; exact hv_ne (congrArg Subtype.val h0)
    by_contra h_none
    push Not at h_none
    have h_all : ∀ m : ℕ, (N_l ^ m) ⟨v, hv⟩ ≠ 0 := by
      intro m
      induction m with
      | zero => exact h0_v
      | succ m ih => exact h_none m ih
    exact h_all k hk_v
  obtain ⟨m, hm_ne, hm_zero⟩ := h_min
  have hw_mem : ((N_l ^ m) ⟨v, hv⟩ : V) ∈ T.eigenspace lam := by
    rw [Module.End.mem_eigenspace_iff]
    have h_eq : (N_l ((N_l ^ m) ⟨v, hv⟩) : V) = ((N_l ^ (m + 1)) ⟨v, hv⟩ : V) := by
      rw [pow_succ']; rfl
    have h_coe : ((N_l ^ (m + 1)) ⟨v, hv⟩ : V) = 0 := by rw [hm_zero]; rfl
    have : T ((N_l ^ m) ⟨v, hv⟩ : V) - lam • ((N_l ^ m) ⟨v, hv⟩ : V) = 0 := by
      rw [← h_coe, ← h_eq]; rfl
    exact sub_eq_zero.mp this
  rw [h_bot, Submodule.mem_bot] at hw_mem
  exact hm_ne (Subtype.ext hw_mem)

-- Zone 4: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Jordan-Chevalley Additive Decomposition Theorem on
finite-dimensional complex vector spaces:
1. There exist `D, N ∈ End_ℂ(V)` with `T = D + N`, `D` diagonalizable, `N` nilpotent,
   `D * N = N * D`, and `D v = λ • v` for every `v ∈ G(λ, T)`.
2. The pair `(D, N)` is unique among all decompositions `T = D' + N'` with `D'`
   diagonalizable, `N'` nilpotent, and `D' * N' = N' * D'`.
3. Every `T`-invariant subspace is `D`- and `N`-invariant, every operator commuting
   with `T` commutes with `D` and `N`, and `E(λ, D) = G(λ, T)` and `σ(D) = σ(T)` for
   all `λ ∈ ℂ`.
-/
theorem jordan_chevalley_decomposition
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ∃ (D N : Module.End ℂ V),
      (T = D + N ∧
        (⨆ lam : ℂ, D.eigenspace lam) = ⊤ ∧
        IsNilpotent N ∧
        D * N = N * D ∧
        (∀ lam : ℂ, ∀ v ∈ T.maxGenEigenspace lam, D v = lam • v)) ∧
      (∀ (D' N' : Module.End ℂ V),
        T = D' + N' →
        (⨆ lam : ℂ, D'.eigenspace lam) = ⊤ →
        IsNilpotent N' →
        D' * N' = N' * D' →
        D' = D ∧ N' = N) ∧
      (∀ (U : Submodule ℂ V),
        (∀ v ∈ U, T v ∈ U) →
        (∀ v ∈ U, D v ∈ U) ∧ (∀ v ∈ U, N v ∈ U)) ∧
      (∀ (S : Module.End ℂ V),
        T * S = S * T →
        D * S = S * D ∧ N * S = S * N) ∧
      (∀ lam : ℂ, D.eigenspace lam = T.maxGenEigenspace lam) ∧
      (∀ lam : ℂ, D.HasEigenvalue lam ↔ T.HasEigenvalue lam) := by
  classical
  -- Part 1: Existence.
  obtain ⟨D, N, h_T_eq, h_D_diag, h_N_nil, h_DN, h_D_action⟩ := exists_jordan_pair T
  have h_sup : (⨆ lam : ℂ, T.maxGenEigenspace lam) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top T
  have h_indep : iSupIndep (fun lam : ℂ => T.maxGenEigenspace lam) :=
    Module.End.independent_maxGenEigenspace T
  -- Helper: any `S` commuting with `T` commutes with `D` and `N`.
  have h_comm : ∀ (S : Module.End ℂ V), T * S = S * T → D * S = S * D ∧ N * S = S * N := by
    intro S hS
    have h_inv : ∀ lam : ℂ, ∀ v ∈ T.maxGenEigenspace lam, S v ∈ T.maxGenEigenspace lam := by
      intro lam v hv
      rw [Module.End.mem_maxGenEigenspace] at hv ⊢
      obtain ⟨k, hk⟩ := hv
      refine ⟨k, ?_⟩
      have h_pow_comm : ((T - lam • (1 : Module.End ℂ V)) ^ k) * S =
          S * ((T - lam • (1 : Module.End ℂ V)) ^ k) := by
        have h1 : (T - lam • (1 : Module.End ℂ V)) * S =
            S * (T - lam • (1 : Module.End ℂ V)) := by
          rw [sub_mul, mul_sub, hS]
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        exact Commute.pow_left h1 k
      have := LinearMap.congr_fun h_pow_comm v
      change ((T - lam • (1 : Module.End ℂ V)) ^ k) (S v) =
        S (((T - lam • (1 : Module.End ℂ V)) ^ k) v) at this
      rw [this, hk, map_zero]
    have h_DS : D * S = S * D := by
      ext v
      refine mem_iSup_induction_of_eq_top (fun lam : ℂ => T.maxGenEigenspace lam) h_sup
        (fun x => (D * S) x = (S * D) x) v ?_ (by simp)
        (fun x y hx hy => by rw [map_add, map_add, hx, hy])
      intro lam x hx
      change D (S x) = S (D x)
      rw [h_D_action lam (S x) (h_inv lam x hx), h_D_action lam x hx, map_smul]
    have h_NS : N * S = S * N := by
      have : N = T - D := eq_sub_of_add_eq' h_T_eq.symm
      rw [this, sub_mul, mul_sub, hS, h_DS]
    exact ⟨h_DS, h_NS⟩
  -- Part 2: Uniqueness.
  have h_uniq : ∀ (D' N' : Module.End ℂ V),
      T = D' + N' →
      (⨆ lam : ℂ, D'.eigenspace lam) = ⊤ →
      IsNilpotent N' →
      D' * N' = N' * D' →
      D' = D ∧ N' = N := by
    intro D' N' h_eq' h_diag' h_nil' h_comm'
    have h_TD' : T * D' = D' * T := by
      rw [h_eq', add_mul, mul_add, h_comm']
    have h_TN' : T * N' = N' * T := by
      rw [h_eq', add_mul, mul_add, h_comm']
    have h_DD' : D * D' = D' * D := (h_comm D' h_TD').1
    have h_NN' : N * N' = N' * N := (h_comm N' h_TN').2
    have h_diff_eq : D - D' = N' - N := by
      have : D + N = D' + N' := h_T_eq.symm.trans h_eq'
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm N' D', this])
    have h_diff_nil : IsNilpotent (N' - N) := by
      rw [sub_eq_add_neg]
      have hc : Commute N' (-N) := (show Commute N' N from h_NN'.symm).neg_right
      exact hc.isNilpotent_add h_nil' h_N_nil.neg
    have h_diff_diag : (⨆ lam : ℂ, (D - D').eigenspace lam) = ⊤ := by
      rw [eq_top_iff, ← h_D_diag]
      apply iSup_le
      intro lam v hv
      have h_indep' := Module.End.eigenspaces_iSupIndep D'
      let e' := directSumEquivOfIndepTop (fun mu : ℂ => D'.eigenspace mu) h_indep' h_diag'
      have h_sum_eq : ∑ mu ∈ (e'.symm v).support, ((e'.symm v mu : D'.eigenspace mu) : V) = v := by
        have h1 : DirectSum.coeLinearMap (fun mu : ℂ => D'.eigenspace mu) (e'.symm v) = v :=
          e'.apply_symm_apply v
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at h1
        exact h1
      rw [← h_sum_eq]
      apply Submodule.sum_mem
      intro mu _
      have h_comp_mem : ((e'.symm v mu : D'.eigenspace mu) : V) ∈ D.eigenspace lam := by
        have h_eq_D : D v = lam • v := by
          rw [Module.End.mem_eigenspace_iff] at hv; exact hv
        have h_sum_D : ∑ nu ∈ (e'.symm v).support, D ((e'.symm v nu : D'.eigenspace nu) : V) =
            ∑ nu ∈ (e'.symm v).support, lam • ((e'.symm v nu : D'.eigenspace nu) : V) := by
          rw [← map_sum, ← Finset.smul_sum, h_sum_eq, h_eq_D]
        have h_each_in : ∀ nu : ℂ, D ((e'.symm v nu : D'.eigenspace nu) : V) -
            lam • ((e'.symm v nu : D'.eigenspace nu) : V) ∈ D'.eigenspace nu := by
          intro nu
          apply Submodule.sub_mem
          · have hnu := (e'.symm v nu).property
            rw [Module.End.mem_eigenspace_iff] at hnu ⊢
            have := LinearMap.congr_fun h_DD'.symm ((e'.symm v nu : D'.eigenspace nu) : V)
            change D' (D ((e'.symm v nu : D'.eigenspace nu) : V)) =
              D (D' ((e'.symm v nu : D'.eigenspace nu) : V)) at this
            rw [this, hnu, map_smul]
          · exact Submodule.smul_mem _ _ (e'.symm v nu).property
        have h_sub_sum : ∑ nu ∈ (e'.symm v).support,
            (D ((e'.symm v nu : D'.eigenspace nu) : V) -
              lam • ((e'.symm v nu : D'.eigenspace nu) : V)) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact h_sum_D
        have h_zero_mu : D ((e'.symm v mu : D'.eigenspace mu) : V) -
            lam • ((e'.symm v mu : D'.eigenspace mu) : V) = 0 := by
          by_cases h_supp : mu ∈ (e'.symm v).support
          · exact eq_zero_of_sum_eq_zero_of_iSupIndep h_indep'
              (fun nu _ => h_each_in nu) h_sub_sum mu h_supp
          · have h_z : (e'.symm v mu) = 0 := by
              by_contra hne
              exact h_supp ((DFinsupp.mem_support_toFun (e'.symm v) mu).mpr hne)
            simp [h_z]
        rw [Module.End.mem_eigenspace_iff]
        exact sub_eq_zero.mp h_zero_mu
      have h_mem_eig : ((e'.symm v mu : D'.eigenspace mu) : V) ∈ (D - D').eigenspace (lam - mu) := by
        rw [Module.End.mem_eigenspace_iff]
        have h1 : D ((e'.symm v mu : D'.eigenspace mu) : V) =
            lam • ((e'.symm v mu : D'.eigenspace mu) : V) := by
          rw [Module.End.mem_eigenspace_iff] at h_comp_mem; exact h_comp_mem
        have h2 : D' ((e'.symm v mu : D'.eigenspace mu) : V) =
            mu • ((e'.symm v mu : D'.eigenspace mu) : V) := by
          have := (e'.symm v mu).property
          rw [Module.End.mem_eigenspace_iff] at this; exact this
        change D _ - D' _ = (lam - mu) • _
        rw [h1, h2, sub_smul]
      exact Submodule.mem_iSup_of_mem (lam - mu) h_mem_eig
    have h_A_zero : D - D' = 0 :=
      eq_zero_of_diag_of_nilpotent (D - D') h_diff_diag (h_diff_eq ▸ h_diff_nil)
    have h_D_eq : D' = D := (sub_eq_zero.mp h_A_zero).symm
    have h_N_eq : N' = N := by
      have : D + N = D' + N' := h_T_eq.symm.trans h_eq'
      rw [h_D_eq] at this
      exact (add_left_cancel this).symm
    exact ⟨h_D_eq, h_N_eq⟩
  -- Part 3.1: `T`-invariant subspaces are `D`- and `N`-invariant (via CRT polynomial).
  have h_inv_sub : ∀ (U : Submodule ℂ V),
      (∀ v ∈ U, T v ∈ U) →
      (∀ v ∈ U, D v ∈ U) ∧ (∀ v ∈ U, N v ∈ U) := by
    intro U hU
    have h_D_poly : ∃ q : Polynomial ℂ, Polynomial.aeval T q = D := by
      obtain ⟨s, hs, _, _, _⟩ := generalized_eigenspace_decomposition T
      let f : ℂ → Polynomial ℂ := fun lam => (Polynomial.X - Polynomial.C lam) ^ Module.finrank ℂ V
      let g : ℂ → Polynomial ℂ := fun lam => ∏ mu ∈ s.erase lam, f mu
      have h_coprime : ∀ lam ∈ s, IsCoprime (f lam) (g lam) := by
        intro lam _
        apply IsCoprime.prod_right
        intro mu hmu
        have hne : mu ≠ lam := (Finset.mem_erase.mp hmu).1
        apply IsCoprime.pow
        have h_ne_sub : lam - mu ≠ 0 := sub_ne_zero.mpr hne.symm
        refine ⟨-Polynomial.C (lam - mu)⁻¹, Polynomial.C (lam - mu)⁻¹, ?_⟩
        calc
          (-Polynomial.C (lam - mu)⁻¹) * (Polynomial.X - Polynomial.C lam) +
              Polynomial.C (lam - mu)⁻¹ * (Polynomial.X - Polynomial.C mu)
              = Polynomial.C (lam - mu)⁻¹ * (Polynomial.C (lam - mu)) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_ne_sub, map_one]
      have h_bezout : ∀ lam : ℂ, lam ∈ s →
          ∃ a b : Polynomial ℂ, a * f lam + b * g lam = 1 :=
        fun lam hlam => h_coprime lam hlam
      choose a b hab using fun (lam : s) => h_bezout lam.val lam.property
      let q : Polynomial ℂ := ∑ lam : s, Polynomial.C lam.val * (b lam * g lam.val)
      refine ⟨q, ?_⟩
      ext v
      refine mem_iSup_induction_of_eq_top (fun lam : ℂ => T.maxGenEigenspace lam) h_sup
        (fun x => Polynomial.aeval T q x = D x) v ?_ (by simp)
        (fun x y hx hy => by rw [map_add, map_add, hx, hy])
      intro mu x hx
      by_cases hmu : mu ∈ s
      · have h_f_zero : ∀ nu : ℂ, ∀ y ∈ T.maxGenEigenspace nu,
            Polynomial.aeval T (f nu) y = 0 := by
          intro nu y hy
          have h_le : T.maxGenEigenspace nu ≤ LinearMap.ker
              ((T - nu • (1 : Module.End ℂ V)) ^ Module.finrank ℂ V) := by
            rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank T nu]
            intro z hz
            exact (Module.End.mem_genEigenspace_nat).mp hz
          have := h_le hy
          simpa [f, Algebra.smul_def] using this
        rw [h_D_action mu x hx]
        simp only [q, map_sum, LinearMap.sum_apply, map_mul, Polynomial.aeval_C,
          Module.End.mul_apply]
        rw [Finset.sum_eq_single ⟨mu, hmu⟩]
        · have h_id : b ⟨mu, hmu⟩ * g mu = 1 - a ⟨mu, hmu⟩ * f mu :=
            eq_sub_of_add_eq' (hab ⟨mu, hmu⟩)
          have h_bg : (Polynomial.aeval T (b ⟨mu, hmu⟩)) ((Polynomial.aeval T (g mu)) x) = x := by
            rw [← mul_apply_eq_comp, ← map_mul, h_id, map_sub, map_one, map_mul,
              LinearMap.sub_apply, Module.End.one_apply, mul_apply_eq_comp,
              h_f_zero mu x hx, map_zero, sub_zero]
          change (algebraMap ℂ (Module.End ℂ V) mu)
            ((Polynomial.aeval T (b ⟨mu, hmu⟩)) ((Polynomial.aeval T (g mu)) x)) = mu • x
          rw [h_bg, Algebra.algebraMap_eq_smul_one]
          simp
        · intro lam _ hne
          have hne' : mu ≠ lam.val := fun h => hne (Subtype.ext h.symm)
          have h_dvd : f mu ∣ g lam.val :=
            Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hne', hmu⟩)
          obtain ⟨r, hr⟩ := h_dvd
          have hr' : g lam.val = r * f mu := by rw [hr, mul_comm]
          rw [hr', map_mul, mul_apply_eq_comp, h_f_zero mu x hx, map_zero, map_zero, map_zero]
        · intro h_abs; exact (h_abs (Finset.mem_univ _)).elim
      · have h_bot : T.maxGenEigenspace mu = ⊥ := by
          by_contra h_ne
          exact hmu ((hs mu).mpr (hasEigenvalue_of_maxGenEigenspace_ne_bot T mu h_ne))
        rw [h_bot, Submodule.mem_bot] at hx
        simp [hx]
    obtain ⟨q, hq⟩ := h_D_poly
    have h_poly_inv : ∀ (p : Polynomial ℂ), ∀ v ∈ U, Polynomial.aeval T p v ∈ U := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        intro v hv
        rw [map_add, LinearMap.add_apply]
        exact U.add_mem (hp₁ v hv) (hp₂ v hv)
      | monomial k c =>
        intro v hv
        rw [Polynomial.aeval_monomial]
        have h_pow_inv : ∀ m : ℕ, (T ^ m) v ∈ U := by
          intro m
          induction m with
          | zero => simpa using hv
          | succ m ih =>
            rw [pow_succ', Module.End.mul_apply]
            exact hU _ ih
        change (c • (T ^ k)) v ∈ U
        rw [LinearMap.smul_apply]
        exact U.smul_mem c (h_pow_inv k)
    have h_D_inv : ∀ v ∈ U, D v ∈ U := by
      intro v hv; rw [← hq]; exact h_poly_inv q v hv
    have h_N_inv : ∀ v ∈ U, N v ∈ U := by
      intro v hv
      have h_eq_N : N = T - D := eq_sub_of_add_eq' h_T_eq.symm
      rw [h_eq_N]
      exact U.sub_mem (hU v hv) (h_D_inv v hv)
    exact ⟨h_D_inv, h_N_inv⟩
  -- Part 3.3: Spectral preservation `E(λ, D) = G(λ, T)` and `σ(D) = σ(T)`.
  have h_eig_eq : ∀ lam : ℂ, D.eigenspace lam = T.maxGenEigenspace lam := by
    intro lam
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      let e := directSumEquivOfIndepTop (fun mu : ℂ => T.maxGenEigenspace mu) h_indep h_sup
      have h_sum_eq : ∑ mu ∈ (e.symm v).support, ((e.symm v mu : T.maxGenEigenspace mu) : V) = v := by
        have h1 : DirectSum.coeLinearMap (fun mu : ℂ => T.maxGenEigenspace mu) (e.symm v) = v :=
          e.apply_symm_apply v
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum] at h1
        exact h1
      rw [← h_sum_eq]
      apply Submodule.sum_mem
      intro mu hmu
      have h_sub_sum : ∑ nu ∈ (e.symm v).support,
          ((nu - lam) • ((e.symm v nu : T.maxGenEigenspace nu) : V)) = 0 := by
        have : ∑ nu ∈ (e.symm v).support, (D - lam • (1 : Module.End ℂ V))
            ((e.symm v nu : T.maxGenEigenspace nu) : V) = 0 := by
          rw [← map_sum, h_sum_eq]
          change D v - lam • v = 0
          exact sub_eq_zero.mpr hv
        convert this using 2 with nu
        change (nu - lam) • _ = D _ - lam • _
        rw [h_D_action nu _ (e.symm v nu).property, sub_smul]
        rfl
      have h_zero_mu : (mu - lam) • ((e.symm v mu : T.maxGenEigenspace mu) : V) = 0 :=
        eq_zero_of_sum_eq_zero_of_iSupIndep h_indep
          (fun nu _ => Submodule.smul_mem _ _ (e.symm v nu).property) h_sub_sum mu hmu
      rcases smul_eq_zero.mp h_zero_mu with h_scal | h_vec
      · have : mu = lam := sub_eq_zero.mp h_scal
        rw [← this]; exact (e.symm v mu).property
      · rw [h_vec]; exact Submodule.zero_mem _
    · intro v hv
      rw [Module.End.mem_eigenspace_iff]
      exact h_D_action lam v hv
  have h_spec_eq : ∀ lam : ℂ, D.HasEigenvalue lam ↔ T.HasEigenvalue lam := by
    intro lam
    constructor
    · intro hD
      rw [Module.End.hasEigenvalue_iff, h_eig_eq lam] at hD
      exact hasEigenvalue_of_maxGenEigenspace_ne_bot T lam hD
    · intro hT
      rw [Module.End.hasEigenvalue_iff, h_eig_eq lam]
      rw [Module.End.hasEigenvalue_iff] at hT
      intro h_bot
      apply hT
      rw [Submodule.eq_bot_iff]
      intro v hv
      have h_le : T.eigenspace lam ≤ T.maxGenEigenspace lam := by
        intro w hw
        rw [Module.End.mem_eigenspace_iff] at hw
        rw [Module.End.mem_maxGenEigenspace]
        exact ⟨1, by simp [pow_one, sub_eq_zero.mpr hw]⟩
      have := h_le hv
      rw [h_bot, Submodule.mem_bot] at this
      exact this
  exact ⟨D, N, ⟨h_T_eq, h_D_diag, h_N_nil, h_DN, h_D_action⟩, h_uniq, h_inv_sub, h_comm,
    h_eig_eq, h_spec_eq⟩

-- Zone 5: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds non-degenerately on `ℂ²` with the Jordan block
`T(z₁, z₂) = (z₁ + z₂, z₂)`, where `D = id`, `N(z₁, z₂) = (z₂, 0)`, `N ≠ 0`,
and `T ≠ D`.
-/
lemma jordan_chevalley_decomposition_witness :
    ∃ (T D N : Module.End ℂ (Fin 2 → ℂ)),
      T = D + N ∧
      D ≠ 0 ∧
      N ≠ 0 ∧
      T ≠ D ∧
      (⨆ lam : ℂ, D.eigenspace lam) = ⊤ ∧
      IsNilpotent N ∧
      D * N = N * D := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 0 + v 1, v 1]
      map_add' := fun u v => by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c v => by
        ext i; fin_cases i
        · simp; ring
        · simp }
  let D : Module.End ℂ (Fin 2 → ℂ) := 1
  let N : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  refine ⟨T, D, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v i; fin_cases i <;> simp [T, D, N]
  · intro h
    have := LinearMap.congr_fun h ![1, 0]
    have := congr_fun this 0
    simp [D] at this
  · intro h
    have := LinearMap.congr_fun h ![0, 1]
    have := congr_fun this 0
    simp [N] at this
  · intro h
    have := LinearMap.congr_fun h ![0, 1]
    have := congr_fun this 0
    simp [T, D] at this
  · rw [eq_top_iff]
    intro v _
    apply Submodule.mem_iSup_of_mem (1 : ℂ)
    rw [Module.End.mem_eigenspace_iff]
    simp [D]
  · refine ⟨2, ?_⟩
    ext v i
    fin_cases i <;> simp [pow_succ, N]
  · simp [D]

-- Zone 6: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.jordan_chevalley_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_chevalley_decomposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.jordan_chevalley_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_chevalley_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
