-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Nilpotent.Defs
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.RestrictionOfShiftedOperators
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Theorem: Block Upper-Triangular Diagonalization via Generalized Eigenspaces
# Markdown Proof: [[Proof of Block Upper-Triangular Diagonalization via Generalized Eigenspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.37
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The nonzero finite-dimensional complex vector space `V` is encoded by `[AddCommGroup V]`,
  `[Module ℂ V]`, `[FiniteDimensional ℂ V]`, and `[Nontrivial V]`. The concatenated basis
  is indexed by the dependent sum `Σ j : Fin m, Fin (d j)` so that each diagonal block
  `A j` has type `Matrix (Fin (d j)) (Fin (d j)) ℂ`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows by induction on dimension that a nilpotent linear operator on a finite-dimensional
complex vector space admits a basis in which its matrix representation is strictly upper
triangular.
-/
private lemma nilpotent_exists_strictly_upper_triangular_basis_aux.{u} :
    ∀ n : ℕ, ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n →
      ∀ (M : Module.End ℂ U), IsNilpotent M →
      ∃ (b : Module.Basis (Fin n) ℂ U),
        ∀ r k : Fin n, k ≤ r → LinearMap.toMatrix b b M r k = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro U _ _ _ h_dim M _
    have : Subsingleton U := (Module.finrank_zero_iff (R := ℂ) (M := U)).mp h_dim
    refine ⟨Module.Basis.mk (v := fun i : Fin 0 => Fin.elim0 i) ?_ ?_, fun r => Fin.elim0 r⟩
    · exact linearIndependent_empty_type
    · intro u _
      have hu : u = 0 := Subsingleton.elim u 0
      rw [hu]
      exact Submodule.zero_mem _
  | succ n ih =>
    intro U _ _ _ h_dim M hM_nil
    have h_nt : Nontrivial U := by
      rw [← Module.finrank_pos_iff (R := ℂ) (M := U)]
      omega
    -- Every nilpotent operator on a nontrivial space has a nonzero vector in its kernel.
    have h_ker_ne_bot : LinearMap.ker M ≠ ⊥ := by
      obtain ⟨k, hk⟩ := hM_nil
      obtain ⟨v, hv⟩ := exists_ne (0 : U)
      have h_min : ∃ m : ℕ, (M ^ m) v ≠ 0 ∧ (M ^ (m + 1)) v = 0 := by
        have hk_v : (M ^ k) v = 0 := by rw [hk]; rfl
        have h0_v : (M ^ 0) v ≠ 0 := by simpa using hv
        by_contra h_none
        push Not at h_none
        have h_all : ∀ m : ℕ, (M ^ m) v ≠ 0 := by
          intro m
          induction m with
          | zero => exact h0_v
          | succ m ihm => exact h_none m ihm
        exact h_all k hk_v
      obtain ⟨m, hm_ne, hm_zero⟩ := h_min
      intro h_bot
      have h_mem : (M ^ m) v ∈ LinearMap.ker M := by
        rw [LinearMap.mem_ker]
        change M ((M ^ m) v) = 0
        rw [← mul_apply_eq_comp, ← pow_succ']
        exact hm_zero
      rw [h_bot, Submodule.mem_bot] at h_mem
      exact hm_ne h_mem
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ker_ne_bot
    have hM_v₀ : M v₀ = 0 := LinearMap.mem_ker.mp hv₀_mem
    let S : Submodule ℂ U := Submodule.span ℂ {v₀}
    have hS_dim : Module.finrank ℂ S = 1 := finrank_span_singleton hv₀_ne
    have hQ_dim : Module.finrank ℂ (U ⧸ S) = n := by
      have h_add := Submodule.finrank_quotient_add_finrank S
      omega
    -- M preserves S = span {v₀}, so it induces a nilpotent operator Mq on U ⧸ S.
    have hS_inv : ∀ u ∈ S, M u ∈ S := by
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      rw [map_smul, hM_v₀, smul_zero]
      exact Submodule.zero_mem S
    let Mq : Module.End ℂ (U ⧸ S) :=
      Submodule.mapQ S S M (fun u hu => hS_inv u hu)
    have hMq_pow : ∀ k : ℕ, ∀ u : U,
        (Mq ^ k) (S.mkQ u) = S.mkQ ((M ^ k) u) := by
      intro k
      induction k with
      | zero => intro u; rfl
      | succ k ihk =>
        intro u
        rw [pow_succ', mul_apply_eq_comp, ihk, pow_succ', mul_apply_eq_comp]
        rfl
    have hMq_nil : IsNilpotent Mq := by
      obtain ⟨k, hk⟩ := hM_nil
      refine ⟨k, ?_⟩
      ext q
      change (Mq ^ k) (S.mkQ q) = 0
      rw [hMq_pow, hk]
      rfl
    obtain ⟨bq, hbq_tri⟩ := ih (U ⧸ S) hQ_dim Mq hMq_nil
    -- Lift each quotient basis vector to U.
    choose w hw using fun i : Fin n => Submodule.Quotient.mk_surjective S (bq i)
    let v : Fin (n + 1) → U := Fin.cons v₀ w
    -- Show that v is linearly independent.
    have h_lin : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hq : ∑ i : Fin n, c i.succ • bq i = 0 := by
        have hmk := congrArg S.mkQ hc
        rw [map_add, map_smul, map_sum, map_zero] at hmk
        have hv0_q : S.mkQ v₀ = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v₀))
        have h_sum_eq : ∑ i : Fin n, S.mkQ (c i.succ • v i.succ) =
            ∑ i : Fin n, c i.succ • bq i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          change c i.succ • Submodule.Quotient.mk (p := S) (w i) = c i.succ • bq i
          rw [hw i]
        simpa [v, hv0_q, h_sum_eq, hw] using hmk
      have hc_succ : ∀ i : Fin n, c i.succ = 0 := by
        exact Fintype.linearIndependent_iff.mp bq.linearIndependent (fun i => c i.succ) hq
      have hc0 : c 0 = 0 := by
        have h0 : c 0 • v₀ = 0 := by
          simpa [v, hc_succ] using hc
        exact (smul_eq_zero.mp h0).resolve_right hv₀_ne
      intro j
      exact Fin.cases hc0 hc_succ j
    have h_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
      have h_card : Fintype.card (Fin (n + 1)) = Module.finrank ℂ U := by
        simp [h_dim]
      have h_eq_span := (basisOfLinearIndependentOfCardEqFinrank h_lin h_card).span_eq
      rw [coe_basisOfLinearIndependentOfCardEqFinrank] at h_eq_span
      exact h_eq_span.symm.le
    let b : Module.Basis (Fin (n + 1)) ℂ U := Module.Basis.mk h_lin h_span
    refine ⟨b, fun r k hrk => ?_⟩
    rw [LinearMap.toMatrix_apply, Module.Basis.mk_apply h_lin h_span k]
    refine Fin.cases ?_ ?_ k hrk
    · intro _
      simp [v, hM_v₀]
    · intro k' hrk'
      refine Fin.cases ?_ ?_ r hrk'
      · intro h_abs
        exact absurd (Fin.le_def.mp h_abs) (Nat.not_succ_le_zero k'.val)
      · intro r' hrk''
        have h_le : k' ≤ r' :=
          Fin.le_def.mpr (Nat.le_of_succ_le_succ (Fin.le_def.mp hrk''))
        have h_exp : M (w k') = ∑ i : Fin (n + 1), b.repr (M (w k')) i • b i :=
          (b.sum_repr (M (w k'))).symm
        have h_proj : Mq (bq k') = ∑ i : Fin n, b.repr (M (w k')) i.succ • bq i := by
          have hmk := congrArg S.mkQ h_exp
          rw [← hw k']
          change S.mkQ (M (w k')) = _
          rw [hmk, map_sum, Fin.sum_univ_succ]
          have hb0 : S.mkQ (b 0) = 0 := by
            rw [Module.Basis.mk_apply]
            change S.mkQ v₀ = 0
            exact (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span (Set.mem_singleton v₀))
          rw [map_smul, hb0, smul_zero, zero_add]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, Module.Basis.mk_apply]
          change b.repr (M (w k')) i.succ • Submodule.Quotient.mk (p := S) (w i) = _
          rw [hw i]
        have h_coeff : b.repr (M (w k')) r'.succ = bq.repr (Mq (bq k')) r' := by
          have h1 := congrArg (fun x => bq.repr x r') h_proj
          rw [map_sum] at h1
          change (bq.repr (Mq (bq k'))) r' =
            (Finsupp.applyAddHom r') (∑ i : Fin n, bq.repr (b.repr (M (w k')) i.succ • bq i)) at h1
          rw [map_sum] at h1
          simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
            Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
          exact h1.symm
        rw [show v k'.succ = w k' from rfl, h_coeff]
        have h_zero := hbq_tri r' k' h_le
        rwa [LinearMap.toMatrix_apply] at h_zero

private lemma nilpotent_exists_strictly_upper_triangular_basis
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Module.End ℂ W) (h_nil : IsNilpotent N) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℂ W)) ℂ W),
      ∀ r k : Fin (Module.finrank ℂ W), k ≤ r →
        LinearMap.toMatrix b b N r k = 0 :=
  nilpotent_exists_strictly_upper_triangular_basis_aux (Module.finrank ℂ W) W rfl N h_nil

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Block Upper-Triangular Diagonalization via Generalized Eigenspaces:
For any linear operator `T` on a nonzero finite-dimensional complex vector space `V`,
there exist distinct eigenvalues `λ₁, …, λₘ` (`m ≥ 1`), positive block sizes
`dⱼ = dim G(λⱼ, T)` summing to `dim V`, a concatenated basis `b` indexed by
`Σ j : Fin m, Fin (d j)`, and upper-triangular blocks `Aⱼ ∈ ℂ^{dⱼ × dⱼ}` with diagonal
entries all equal to `λⱼ`, such that the matrix of `T` in basis `b` is block diagonal
with diagonal blocks `A₁, …, Aₘ`.
-/
theorem block_upper_triangular_diagonalization
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : Module.End ℂ V) :
    ∃ (m : ℕ) (lam : Fin m → ℂ) (d : Fin m → ℕ)
      (b : Module.Basis (Σ j : Fin m, Fin (d j)) ℂ V)
      (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℂ),
      0 < m ∧
      Function.Injective lam ∧
      (∀ j : Fin m, T.HasEigenvalue (lam j)) ∧
      (∀ μ : ℂ, T.HasEigenvalue μ → ∃ j : Fin m, lam j = μ) ∧
      (∀ j : Fin m, 0 < d j) ∧
      (∀ j : Fin m, d j = Module.finrank ℂ (T.maxGenEigenspace (lam j))) ∧
      (∑ j : Fin m, d j = Module.finrank ℂ V) ∧
      (∀ (j : Fin m) (r k : Fin (d j)), k < r → A j r k = 0) ∧
      (∀ (j : Fin m) (k : Fin (d j)), A j k k = lam j) ∧
      (∀ (i j : Fin m) (r : Fin (d i)) (k : Fin (d j)),
        LinearMap.toMatrix b b T ⟨i, r⟩ ⟨j, k⟩ =
          if h : i = j then A j (h ▸ r) k else 0) := by
  classical
  -- Milestone 1: Apply the Generalized Eigenspace Decomposition Theorem.
  obtain ⟨s, hs_eig, ⟨h_indep, _h_sup⟩, hs_props, h_dim_sum⟩ :=
    generalized_eigenspace_decomposition T
  let m : ℕ := s.card
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let lam : Fin m → ℂ := fun j => (e j : ℂ)
  let d : Fin m → ℕ := fun j => Module.finrank ℂ (T.maxGenEigenspace (lam j))
  have h_lam_mem : ∀ j : Fin m, lam j ∈ s := fun j => (e j).property
  have h_lam_inj : Function.Injective lam := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have h_lam_eig : ∀ j : Fin m, T.HasEigenvalue (lam j) :=
    fun j => (hs_eig (lam j)).mp (h_lam_mem j)
  have h_lam_surj : ∀ μ : ℂ, T.HasEigenvalue μ → ∃ j : Fin m, lam j = μ := by
    intro μ hμ
    have hμ_mem : μ ∈ s := (hs_eig μ).mpr hμ
    exact ⟨e.symm ⟨μ, hμ_mem⟩, by simp [lam]⟩
  have h_d_pos : ∀ j : Fin m, 0 < d j := by
    intro j
    have h_ne_bot : T.maxGenEigenspace (lam j) ≠ ⊥ := (hs_props (lam j) (h_lam_mem j)).1
    exact Module.finrank_pos_iff_exists_ne_zero.mpr (by
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
      exact ⟨⟨v, hv_mem⟩, fun h => hv_ne (congrArg Subtype.val h)⟩)
  have h_sum_d : ∑ j : Fin m, d j = Module.finrank ℂ V := by
    rw [h_dim_sum]
    change ∑ j : Fin m, Module.finrank ℂ (T.maxGenEigenspace (e j : ℂ)) = _
    rw [Fintype.sum_equiv e (fun j => Module.finrank ℂ (T.maxGenEigenspace (e j : ℂ)))
      (fun x : s => Module.finrank ℂ (T.maxGenEigenspace (x : ℂ))) (fun _ => rfl)]
    exact Finset.sum_coe_sort s (fun μ => Module.finrank ℂ (T.maxGenEigenspace μ))
  have h_m_pos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := by omega
    have h_v_pos : 0 < Module.finrank ℂ V := Module.finrank_pos
    have h_zero : ∑ j : Fin m, d j = 0 :=
      Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
    omega
  -- Milestone 2: On each G(lam j, T), pick a basis making N_j strictly upper triangular.
  have h_block_basis : ∀ j : Fin m,
      ∃ (bj : Module.Basis (Fin (d j)) ℂ (T.maxGenEigenspace (lam j))),
        ∀ r k : Fin (d j), k ≤ r →
          LinearMap.toMatrix bj bj
            ((T - lam j • (1 : Module.End ℂ V)).restrict
              (shifted_mapsTo_maxGenEigenspace T (lam j) (lam j))) r k = 0 := by
    intro j
    have h_nil := (hs_props (lam j) (h_lam_mem j)).2.2.1
    exact nilpotent_exists_strictly_upper_triangular_basis _ h_nil
  choose bj hbj_strict using h_block_basis
  -- Define the restricted operator T_j and its matrix A_j = toMatrix bj bj T_j.
  let Tj : (j : Fin m) → Module.End ℂ (T.maxGenEigenspace (lam j)) :=
    fun j => T.restrict (hs_props (lam j) (h_lam_mem j)).2.1
  let A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℂ :=
    fun j => LinearMap.toMatrix (bj j) (bj j) (Tj j)
  -- Milestone 3: Relate T_j = lam j • 1 + N_j to establish upper triangularity and diagonal.
  have h_A_eq : ∀ j : Fin m,
      A j = lam j • (1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) +
        LinearMap.toMatrix (bj j) (bj j)
          ((T - lam j • (1 : Module.End ℂ V)).restrict
            (shifted_mapsTo_maxGenEigenspace T (lam j) (lam j))) := by
    intro j
    have h_op : Tj j = lam j • (1 : Module.End ℂ (T.maxGenEigenspace (lam j))) +
        (T - lam j • (1 : Module.End ℂ V)).restrict
          (shifted_mapsTo_maxGenEigenspace T (lam j) (lam j)) := by
      ext v
      simp [Tj, sub_eq_add_neg]
    dsimp [A]
    rw [h_op, map_add, map_smul, LinearMap.toMatrix_one]
  have h_A_upper : ∀ (j : Fin m) (r k : Fin (d j)), k < r → A j r k = 0 := by
    intro j r k hkr
    rw [h_A_eq j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      ne_of_gt hkr, ite_false, mul_zero, zero_add]
    exact hbj_strict j r k (le_of_lt hkr)
  have h_A_diag : ∀ (j : Fin m) (k : Fin (d j)), A j k k = lam j := by
    intro j k
    rw [h_A_eq j]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
      mul_one]
    rw [hbj_strict j k k le_rfl, add_zero]
  -- Milestone 4: Concatenate the bases bj across the internal direct sum decomposition.
  let v : (Σ j : Fin m, Fin (d j)) → V := fun p => (bj p.1 p.2 : V)
  have h_indep_m : iSupIndep (fun j : Fin m => T.maxGenEigenspace (lam j)) :=
    h_indep.comp e.injective
  have h_v_indep : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sigma] at hc
    have h_zero_j : ∀ j : Fin m, ∑ k : Fin (d j), c ⟨j, k⟩ • (bj j k : V) = 0 := by
      have h_mem : ∀ j : Fin m, ∑ k : Fin (d j), c ⟨j, k⟩ • (bj j k : V) ∈
          T.maxGenEigenspace (lam j) := fun j =>
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bj j k).property
      intro j
      have hd : Disjoint (T.maxGenEigenspace (lam j))
          (⨆ (i : Fin m) (_ : i ≠ j), T.maxGenEigenspace (lam i)) :=
        (iSupIndep_def.mp h_indep_m) j
      have h_eq_neg : ∑ k : Fin (d j), c ⟨j, k⟩ • (bj j k : V) =
          - ∑ i ∈ Finset.univ.erase j, ∑ k : Fin (d i), c ⟨i, k⟩ • (bj i k : V) := by
        have h_split := Finset.add_sum_erase Finset.univ
          (fun i : Fin m => ∑ k : Fin (d i), c ⟨i, k⟩ • (bj i k : V)) (Finset.mem_univ j)
        rw [hc] at h_split
        exact eq_neg_of_add_eq_zero_left h_split
      have h_mem_sup : ∑ k : Fin (d j), c ⟨j, k⟩ • (bj j k : V) ∈
          ⨆ (i : Fin m) (_ : i ≠ j), T.maxGenEigenspace (lam i) := by
        rw [h_eq_neg]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hij (h_mem i))
      have h_bot : ∑ k : Fin (d j), c ⟨j, k⟩ • (bj j k : V) ∈ (⊥ : Submodule ℂ V) := by
        rw [← hd.eq_bot]
        exact ⟨h_mem j, h_mem_sup⟩
      exact (Submodule.mem_bot ℂ).mp h_bot
    intro p
    have h_sub : ∑ k : Fin (d p.1), c ⟨p.1, k⟩ • bj p.1 k = 0 := by
      apply Subtype.ext
      simpa using h_zero_j p.1
    exact Fintype.linearIndependent_iff.mp (bj p.1).linearIndependent
      (fun k => c ⟨p.1, k⟩) h_sub p.2
  have h_card : Fintype.card (Σ j : Fin m, Fin (d j)) = Module.finrank ℂ V := by
    simp [h_sum_d]
  have : Nonempty (Σ j : Fin m, Fin (d j)) :=
    ⟨⟨⟨0, h_m_pos⟩, ⟨0, h_d_pos ⟨0, h_m_pos⟩⟩⟩⟩
  let b : Module.Basis (Σ j : Fin m, Fin (d j)) ℂ V :=
    basisOfLinearIndependentOfCardEqFinrank h_v_indep h_card
  have hb_apply : ∀ p : Σ j : Fin m, Fin (d j), b p = (bj p.1 p.2 : V) := by
    intro p
    exact coe_basisOfLinearIndependentOfCardEqFinrank h_v_indep h_card ▸ rfl
  -- Milestone 5: Verify the block diagonal matrix identity.
  have h_mat : ∀ (i j : Fin m) (r : Fin (d i)) (k : Fin (d j)),
      LinearMap.toMatrix b b T ⟨i, r⟩ ⟨j, k⟩ =
        if h : i = j then A j (h ▸ r) k else 0 := by
    intro i j r k
    rw [LinearMap.toMatrix_apply, hb_apply ⟨j, k⟩]
    have h_exp : T (bj j k : V) = ∑ r' : Fin (d j), A j r' k • b ⟨j, r'⟩ := by
      have h_sub : Tj j (bj j k) = ∑ r' : Fin (d j), A j r' k • bj j r' := by
        calc
          Tj j (bj j k) = ∑ r' : Fin (d j), (bj j).repr (Tj j (bj j k)) r' • bj j r' :=
            ((bj j).sum_repr (Tj j (bj j k))).symm
          _ = ∑ r' : Fin (d j), A j r' k • bj j r' := by
            refine Finset.sum_congr rfl fun r' _ => ?_
            simp [A, LinearMap.toMatrix_apply]
      have h_coe := congrArg Subtype.val h_sub
      simpa [Tj, hb_apply] using h_coe
    rw [h_exp, map_sum]
    change (Finsupp.applyAddHom (⟨i, r⟩ : Σ j : Fin m, Fin (d j)))
        (∑ r' : Fin (d j), b.repr (A j r' k • b ⟨j, r'⟩)) = _
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases h : i = j
    · subst h
      simp
    · simp only [h, dite_false]
      refine Finset.sum_eq_zero fun r' _ => ?_
      have hne : (⟨j, r'⟩ : Σ j : Fin m, Fin (d j)) ≠ ⟨i, r⟩ := by
        intro heq
        exact h (congrArg Sigma.fst heq).symm
      simp [hne]
  exact ⟨m, lam, d, b, A, h_m_pos, h_lam_inj, h_lam_eig, h_lam_surj,
    h_d_pos, (fun _ => rfl), h_sum_d, h_A_upper, h_A_diag, h_mat⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `block_upper_triangular_diagonalization` are jointly
satisfiable by the non-diagonalizable operator `T(z₁, z₂, z₃) = (z₁ + z₂, z₂, 2z₃)` on `ℂ³`.
-/
lemma block_upper_triangular_diagonalization_witness :
    ∃ (T : Module.End ℂ (Fin 3 → ℂ)),
      Nontrivial (Fin 3 → ℂ) ∧
      Module.finrank ℂ (Fin 3 → ℂ) = 3 ∧
      T ≠ LinearMap.id ∧
      ∃ (m : ℕ) (lam : Fin m → ℂ) (d : Fin m → ℕ)
        (b : Module.Basis (Σ j : Fin m, Fin (d j)) ℂ (Fin 3 → ℂ))
        (A : (j : Fin m) → Matrix (Fin (d j)) (Fin (d j)) ℂ),
        0 < m ∧
        Function.Injective lam ∧
        (∀ j : Fin m, T.HasEigenvalue (lam j)) ∧
        (∀ μ : ℂ, T.HasEigenvalue μ → ∃ j : Fin m, lam j = μ) ∧
        (∀ j : Fin m, 0 < d j) ∧
        (∀ j : Fin m, d j = Module.finrank ℂ (T.maxGenEigenspace (lam j))) ∧
        (∑ j : Fin m, d j = Module.finrank ℂ (Fin 3 → ℂ)) ∧
        (∀ (j : Fin m) (r k : Fin (d j)), k < r → A j r k = 0) ∧
        (∀ (j : Fin m) (k : Fin (d j)), A j k k = lam j) ∧
        (∀ (i j : Fin m) (r : Fin (d i)) (k : Fin (d j)),
          LinearMap.toMatrix b b T ⟨i, r⟩ ⟨j, k⟩ =
            if h : i = j then A j (h ▸ r) k else 0) := by
  let T : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun z i =>
        match i with
        | 0 => z 0 + z 1
        | 1 => z 1
        | 2 => 2 * z 2
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_assoc, add_left_comm, add_comm, mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_add, mul_left_comm] }
  refine ⟨T, inferInstance, by simp, ?_, ?_⟩
  · intro h_eq
    have h_val := congrArg
      (fun f : Module.End ℂ (Fin 3 → ℂ) => f (fun i => if i = 1 then 1 else 0) 0) h_eq
    simp [T] at h_val
  · exact block_upper_triangular_diagonalization T

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.block_upper_triangular_diagonalization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms block_upper_triangular_diagonalization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.block_upper_triangular_diagonalization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms block_upper_triangular_diagonalization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
