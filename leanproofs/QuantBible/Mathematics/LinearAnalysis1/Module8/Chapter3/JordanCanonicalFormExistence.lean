-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.RestrictionOfShiftedOperators
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.GeneralizedEigenspaceDecomposition
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.NilpotentChainBasisDecomposition

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 3 - Characteristic and Minimal Polynomials
# Target: Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C
# Markdown Proof: [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.39
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is `ℂ`, the generalized eigenspace `G(λ, T)` is represented by
  `Module.End.maxGenEigenspace T lam`, and the eigenspace `E(λ, T)` is represented by
  `T.eigenspace lam`. The Jordan block structure of `M(T, B)` is expressed directly through
  the action of `T` on the basis vectors of each Jordan chain (equations (4) and (5) of the
  Markdown proof).
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3

open Module
open scoped DirectSum
open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that the kernel of `(T - λ I)|_{G(λ, T)}` has the same dimension as the
eigenspace `E(λ, T)`.
-/
private lemma finrank_ker_shifted_restrict_eq_finrank_eigenspace
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (lam : ℂ) :
    Module.finrank ℂ
      (LinearMap.ker ((T - lam • (1 : Module.End ℂ V)).restrict
        (shifted_mapsTo_maxGenEigenspace T lam lam))) =
    Module.finrank ℂ (T.eigenspace lam) := by
  let N := (T - lam • (1 : Module.End ℂ V)).restrict
    (shifted_mapsTo_maxGenEigenspace T lam lam)
  let e : LinearMap.ker N ≃ₗ[ℂ] T.eigenspace lam :=
    { toFun := fun v => ⟨v.val.val, by
        rw [Module.End.mem_eigenspace_iff]
        have hv : N v.val = 0 := LinearMap.mem_ker.mp v.property
        have hsub : T v.val.val - lam • v.val.val = 0 := congrArg Subtype.val hv
        exact sub_eq_zero.mp hsub⟩
      invFun := fun w => ⟨⟨w.val, by
        rw [Module.End.mem_maxGenEigenspace]
        refine ⟨1, ?_⟩
        have hw : T w.val = lam • w.val := Module.End.mem_eigenspace_iff.mp w.property
        simp [LinearMap.sub_apply, LinearMap.smul_apply, hw]⟩, by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        have hw : T w.val = lam • w.val := Module.End.mem_eigenspace_iff.mp w.property
        change T w.val - lam • w.val = 0
        exact sub_eq_zero.mpr hw⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq

-- Zone 5: Primary Target Theorem

/--
Establishes the existence of a Jordan basis and Jordan canonical form for every linear
operator `T` on a finite-dimensional complex vector space `V`.
-/
theorem jordan_canonical_form_existence
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ∃ (s : Finset ℂ) (r : s → ℕ) (k : (lam : s) → Fin (r lam) → ℕ),
      (∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) ∧
      (∀ lam : s, 1 ≤ r lam) ∧
      (∀ (lam : s) (i : Fin (r lam)), 1 ≤ k lam i) ∧
      (∀ lam : s,
        ∑ i : Fin (r lam), k lam i =
          Module.finrank ℂ (T.maxGenEigenspace (lam : ℂ))) ∧
      (∀ lam : s,
        r lam = Module.finrank ℂ (T.eigenspace (lam : ℂ))) ∧
      (∃ b : Basis ((lam : s) × (i : Fin (r lam)) × Fin (k lam i)) ℂ V,
        ∀ (lam : s) (i : Fin (r lam)) (j : Fin (k lam i)),
          (j.val = 0 → T (b ⟨lam, i, j⟩) = (lam : ℂ) • b ⟨lam, i, j⟩) ∧
          (∀ h : 0 < j.val,
            T (b ⟨lam, i, j⟩) =
              b ⟨lam, i, ⟨j.val - 1, by omega⟩⟩ + (lam : ℂ) • b ⟨lam, i, j⟩)) := by
  classical
  -- Milestone 1: Apply Generalized Eigenspace Decomposition to `T`.
  obtain ⟨s, hs_eig, ⟨h_indep, h_sup⟩, h_props, h_dim_sum⟩ :=
    generalized_eigenspace_decomposition T
  -- Milestone 2: For each eigenvalue `lam ∈ s`, apply Nilpotent Chain Basis Decomposition
  -- to `N_lam := (T - lam I)|_{G(lam, T)}`.
  have h_chain_exists :
      ∀ lam : s,
        ∃ (q : ℕ) (kl : Fin q → ℕ) (w : Fin q → T.maxGenEigenspace (lam : ℂ)),
          (1 ≤ q) ∧
          (∀ i, 1 ≤ kl i) ∧
          (∑ i, kl i = Module.finrank ℂ (T.maxGenEigenspace (lam : ℂ))) ∧
          (∀ i,
            (((T - (lam : ℂ) • (1 : Module.End ℂ V)).restrict
              (shifted_mapsTo_maxGenEigenspace T lam lam)) ^ kl i) (w i) = 0) ∧
          (q = Module.finrank ℂ (T.eigenspace (lam : ℂ))) ∧
          (∃ bl : Basis ((i : Fin q) × Fin (kl i)) ℂ (T.maxGenEigenspace (lam : ℂ)),
            ∀ p, bl p =
              (((T - (lam : ℂ) • (1 : Module.End ℂ V)).restrict
                (shifted_mapsTo_maxGenEigenspace T lam lam)) ^ (kl p.1 - 1 - p.2.val)) (w p.1)) := by
    intro lam
    have ⟨h_ne_bot, _, h_nil, _⟩ := h_props (lam : ℂ) lam.property
    set N := (T - (lam : ℂ) • (1 : Module.End ℂ V)).restrict
      (shifted_mapsTo_maxGenEigenspace T lam lam)
    have h_dim_pos : 1 ≤ Module.finrank ℂ (T.maxGenEigenspace (lam : ℂ)) := by
      have : Nontrivial (T.maxGenEigenspace (lam : ℂ)) := by
        rw [Submodule.nontrivial_iff_ne_bot]
        exact h_ne_bot
      exact Module.finrank_pos
    obtain ⟨q, kl, w, hq_pos, _, hkl_pos, hkl_sum, _, hw_kill, _, ⟨bl, hbl⟩, ⟨bk, _⟩⟩ :=
      nilpotent_chain_basis_decomposition N h_nil
    have hq_eq : q = Module.finrank ℂ (T.eigenspace (lam : ℂ)) := by
      have h_ker_eq := finrank_ker_shifted_restrict_eq_finrank_eigenspace T (lam : ℂ)
      have h_card : Module.finrank ℂ (LinearMap.ker N) = q := by
        have := Module.finrank_eq_card_basis bk
        simpa using this
      exact h_card.symm.trans h_ker_eq
    exact ⟨q, kl, w, hq_pos h_dim_pos, hkl_pos, hkl_sum, hw_kill, hq_eq, ⟨bl, hbl⟩⟩
  -- Choose the chain data for each eigenvalue `lam ∈ s`.
  choose r k w hr_pos hk_pos hk_sum hw_kill hr_eq hbl_ex using h_chain_exists
  choose bl hbl using hbl_ex
  -- Milestone 3: Concatenate the bases `bl lam` into a basis of `V`.
  let v_fn : ((lam : s) × (i : Fin (r lam)) × Fin (k lam i)) → V :=
    fun p => (bl p.1 p.2 : V)
  have h_li : LinearIndependent ℂ v_fn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h_sum_zero :
        ∑ lam : s, (∑ q : (i : Fin (r lam)) × Fin (k lam i),
          c ⟨lam, q⟩ • bl lam q : T.maxGenEigenspace (lam : ℂ)).val = 0 := by
      simpa [v_fn, Fintype.sum_sigma, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc
    have h_split :
        (∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q :
            T.maxGenEigenspace (p.1 : ℂ)).val +
          ∑ lam ∈ Finset.univ.erase p.1,
            (∑ q : (i : Fin (r lam)) × Fin (k lam i), c ⟨lam, q⟩ • bl lam q :
              T.maxGenEigenspace (lam : ℂ)).val = 0 := by
      rw [Finset.add_sum_erase Finset.univ
        (fun lam : s =>
          (∑ q : (i : Fin (r lam)) × Fin (k lam i), c ⟨lam, q⟩ • bl lam q :
            T.maxGenEigenspace (lam : ℂ)).val)
        (Finset.mem_univ p.1)]
      exact h_sum_zero
    have h_mem_sup :
        (∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q :
            T.maxGenEigenspace (p.1 : ℂ)).val ∈
          ⨆ (lam : s) (_ : lam ≠ p.1), T.maxGenEigenspace (lam : ℂ) := by
      have h_eq :
          (∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q :
              T.maxGenEigenspace (p.1 : ℂ)).val =
            -(∑ lam ∈ Finset.univ.erase p.1,
              (∑ q : (i : Fin (r lam)) × Fin (k lam i), c ⟨lam, q⟩ • bl lam q :
                T.maxGenEigenspace (lam : ℂ)).val) :=
        eq_neg_of_add_eq_zero_left h_split
      rw [h_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun lam hlam => ?_)
      have hne : lam ≠ p.1 := (Finset.mem_erase.mp hlam).1
      exact Submodule.mem_iSup_of_mem lam
        (Submodule.mem_iSup_of_mem hne (∑ q, c ⟨lam, q⟩ • bl lam q).property)
    have h_disj := iSupIndep_def.mp h_indep p.1
    have h_lam_val_zero :
        (∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q :
            T.maxGenEigenspace (p.1 : ℂ)).val = 0 := by
      have h_mem_inf :
          (∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q :
              T.maxGenEigenspace (p.1 : ℂ)).val ∈
            T.maxGenEigenspace (p.1 : ℂ) ⊓
              ⨆ (lam : s) (_ : lam ≠ p.1), T.maxGenEigenspace (lam : ℂ) :=
        ⟨(∑ q, c ⟨p.1, q⟩ • bl p.1 q).property, h_mem_sup⟩
      rwa [h_disj.eq_bot, Submodule.mem_bot] at h_mem_inf
    have h_lam_zero : ∑ q : (i : Fin (r p.1)) × Fin (k p.1 i), c ⟨p.1, q⟩ • bl p.1 q = 0 :=
      Subtype.ext h_lam_val_zero
    exact Fintype.linearIndependent_iff.mp (bl p.1).linearIndependent
      (fun q => c ⟨p.1, q⟩) h_lam_zero p.2
  have h_card : Fintype.card ((lam : s) × (i : Fin (r lam)) × Fin (k lam i)) =
      Module.finrank ℂ V := by
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_sigma, Fintype.card_fin]
    rw [h_dim_sum]
    calc
      ∑ lam : s, ∑ i : Fin (r lam), k lam i
          = ∑ lam : s, Module.finrank ℂ (T.maxGenEigenspace (lam : ℂ)) :=
            Finset.sum_congr rfl (fun lam _ => hk_sum lam)
      _ = ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam) :=
            Finset.sum_coe_sort s (fun lam => Module.finrank ℂ (T.maxGenEigenspace lam))
  have h_span : ⊤ ≤ Submodule.span ℂ (Set.range v_fn) := by
    by_cases hne : Nonempty ((lam : s) × (i : Fin (r lam)) × Fin (k lam i))
    · have h_eq : Submodule.span ℂ (Set.range v_fn) = ⊤ :=
        h_li.span_eq_top_of_card_eq_finrank h_card
      exact h_eq.ge
    · have h_empty : IsEmpty ((lam : s) × (i : Fin (r lam)) × Fin (k lam i)) :=
        not_nonempty_iff.mp hne
      have h_dim0 : Module.finrank ℂ V = 0 := by
        rw [← h_card]
        exact Fintype.card_eq_zero
      have h_sub : Subsingleton V := Module.finrank_zero_iff.mp h_dim0
      intro x _
      have : x = 0 := Subsingleton.elim x 0
      rw [this]
      exact Submodule.zero_mem _
  let b : Basis ((lam : s) × (i : Fin (r lam)) × Fin (k lam i)) ℂ V :=
    Basis.mk h_li h_span
  have hb_apply :
      ∀ (lam : s) (i : Fin (r lam)) (j : Fin (k lam i)),
        b ⟨lam, i, j⟩ = (bl lam ⟨i, j⟩ : V) := by
    intro lam i j
    simp [b, v_fn]
  -- Milestone 4: Verify the Jordan block action equations (4) and (5).
  refine ⟨s, r, k, hs_eig, hr_pos, hk_pos, hk_sum, hr_eq, ⟨b, ?_⟩⟩
  intro lam i j
  set N := (T - (lam : ℂ) • (1 : Module.End ℂ V)).restrict
    (shifted_mapsTo_maxGenEigenspace T lam lam)
  have h_Tv : T (b ⟨lam, i, j⟩) = (N (bl lam ⟨i, j⟩) : V) + (lam : ℂ) • b ⟨lam, i, j⟩ := by
    rw [hb_apply]
    change T (bl lam ⟨i, j⟩ : V) =
      (T (bl lam ⟨i, j⟩ : V) - (lam : ℂ) • (bl lam ⟨i, j⟩ : V)) +
        (lam : ℂ) • (bl lam ⟨i, j⟩ : V)
    abel
  constructor
  · intro hj0
    rw [h_Tv]
    have h_N_zero : N (bl lam ⟨i, j⟩) = 0 := by
      rw [hbl lam ⟨i, j⟩]
      have h_pow : N ((N ^ (k lam i - 1 - j.val)) (w lam i)) = (N ^ (k lam i)) (w lam i) := by
        rw [← mul_apply_eq_comp, ← pow_succ']
        have h_exp : k lam i - 1 - j.val + 1 = k lam i := by
          have := hk_pos lam i
          omega
        rw [h_exp]
      rw [h_pow, hw_kill lam i]
    rw [h_N_zero]
    simp
  · intro hj_pos
    rw [h_Tv, hb_apply lam i ⟨j.val - 1, by omega⟩]
    have h_N_shift : N (bl lam ⟨i, j⟩) = bl lam ⟨i, ⟨j.val - 1, by omega⟩⟩ := by
      rw [hbl lam ⟨i, j⟩, hbl lam ⟨i, ⟨j.val - 1, by omega⟩⟩]
      change (N * N ^ (k lam i - 1 - j.val)) (w lam i) =
        (N ^ (k lam i - 1 - (j.val - 1))) (w lam i)
      rw [← pow_succ']
      have h_exp : k lam i - 1 - j.val + 1 = k lam i - 1 - (j.val - 1) := by
        have := j.isLt
        omega
      rw [h_exp]
    rw [h_N_shift]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `jordan_canonical_form_existence` are jointly satisfiable
by the concrete operator `T(z₁, z₂, z₃) = (2 z₁ + z₂, 2 z₂, 3 z₃)` on `ℂ³`, which has
Jordan canonical form `diag(J₂(2), J₁(3))`.
-/
lemma jordan_canonical_form_existence_witness :
    ∃ (T : Module.End ℂ (Fin 3 → ℂ)),
      Nontrivial (Fin 3 → ℂ) ∧
      T ≠ 0 ∧
      T.HasEigenvalue 2 ∧
      T.HasEigenvalue 3 := by
  let T : Module.End ℂ (Fin 3 → ℂ) :=
    { toFun := fun z => ![2 * z 0 + z 1, 2 * z 1, 3 * z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨T, inferInstance, ?_, ?_, ?_⟩
  · intro h0
    have := congr_arg (fun f : Module.End ℂ (Fin 3 → ℂ) => f ![1, 0, 0] 0) h0
    simp [T] at this
  · rw [Module.End.hasEigenvalue_iff]
    intro h_bot
    have h_mem : (![1, 0, 0] : Fin 3 → ℂ) ∈ T.eigenspace 2 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have := congr_fun h_mem 0
    simp at this
  · rw [Module.End.hasEigenvalue_iff]
    intro h_bot
    have h_mem : (![0, 0, 1] : Fin 3 → ℂ) ∈ T.eigenspace 3 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have := congr_fun h_mem 2
    simp at this

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.jordan_canonical_form_existence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_canonical_form_existence

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.jordan_canonical_form_existence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jordan_canonical_form_existence_witness

end QuantBible.LinearAnalysis1.Module8.Chapter3
