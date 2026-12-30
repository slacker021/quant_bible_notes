-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Nilpotent.Defs
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.RestrictionOfShiftedOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces
# Markdown Proof: [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 8.23
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is `ℂ`, the generalized eigenspace `G(λ, T)` is represented by
  Mathlib's canonical `Module.End.maxGenEigenspace T lam`, and the distinct eigenvalues
  of `T` are collected in a finite set `s : Finset ℂ` characterized by
  `∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

open QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Generalized Eigenspace Decomposition Theorem on finite-dimensional
complex vector spaces:
1. There exists a finite set `s : Finset ℂ` of all distinct eigenvalues of `T` such that
   `V` decomposes as the internal direct sum of the generalized eigenspaces
   `G(λ, T)` for `λ ∈ s`.
2. For each `λ ∈ s`, `G(λ, T)` is nonzero and `T`-invariant, `(T - λ • 1)|_{G(λ, T)}`
   is nilpotent, and `(T - μ • 1)|_{G(λ, T)}` is bijective for every `μ ≠ λ`.
3. `dim V = ∑_{λ ∈ s} dim G(λ, T)`.
-/
theorem generalized_eigenspace_decomposition
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) :
    ∃ s : Finset ℂ,
      (∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) ∧
      (iSupIndep (fun lam : s => T.maxGenEigenspace (lam : ℂ)) ∧
        (⨆ lam : s, T.maxGenEigenspace (lam : ℂ)) = ⊤) ∧
      (∀ lam ∈ s,
        T.maxGenEigenspace lam ≠ ⊥ ∧
        (∀ v ∈ T.maxGenEigenspace lam, T v ∈ T.maxGenEigenspace lam) ∧
        IsNilpotent
          ((T - lam • (1 : Module.End ℂ V)).restrict
            (shifted_mapsTo_maxGenEigenspace T lam lam)) ∧
        (∀ mu : ℂ, mu ≠ lam →
          Function.Bijective
            ((T - mu • (1 : Module.End ℂ V)).restrict
              (shifted_mapsTo_maxGenEigenspace T lam mu)))) ∧
      Module.finrank ℂ V = ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam) := by
  classical
  -- Use Mathlib's `IsAlgClosed` existence of the generalized eigenspace decomposition.
  have h_sup : (⨆ lam : ℂ, T.maxGenEigenspace lam) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top T
  have h_indep : iSupIndep (fun lam : ℂ => T.maxGenEigenspace lam) :=
    Module.End.independent_maxGenEigenspace T
  -- Show that `lam` has a nonzero generalized eigenspace iff `lam` is an eigenvalue.
  have h_ne_bot_iff : ∀ lam : ℂ, T.maxGenEigenspace lam ≠ ⊥ ↔ T.HasEigenvalue lam := by
    intro lam
    constructor
    · intro hne
      have h_nil := (restriction_shifted_nilpotent T lam).1
      obtain ⟨k, hk⟩ := h_nil
      have h_ex : ∃ v : T.maxGenEigenspace lam, v ≠ 0 := by
        by_contra h
        push Not at h
        apply hne
        rw [Submodule.eq_bot_iff]
        intro v hv
        exact congrArg Subtype.val (h ⟨v, hv⟩)
      obtain ⟨v, hv⟩ := h_ex
      have h_has_eig : ∃ w : V, w ≠ 0 ∧ (T - lam • (1 : Module.End ℂ V)) w = 0 := by
        set N := (T - lam • (1 : Module.End ℂ V)).restrict
          (shifted_mapsTo_maxGenEigenspace T lam lam)
        have h_min : ∃ m : ℕ, (N ^ m) v ≠ 0 ∧ (N ^ (m + 1)) v = 0 := by
          have hk_v : (N ^ k) v = 0 := by rw [hk]; rfl
          have h0_v : (N ^ 0) v ≠ 0 := by simpa using hv
          by_contra h_none
          push Not at h_none
          have h_all : ∀ m : ℕ, (N ^ m) v ≠ 0 := by
            intro m
            induction m with
            | zero => exact h0_v
            | succ m ih => exact h_none m ih
          exact h_all k hk_v
        obtain ⟨m, hm_ne, hm_zero⟩ := h_min
        refine ⟨((N ^ m) v : V), ?_, ?_⟩
        · intro hw
          exact hm_ne (Subtype.ext hw)
        · have h_eq : (N ((N ^ m) v) : V) = ((N ^ (m + 1)) v : V) := by
            rw [pow_succ']; rfl
          have h_coe : ((N ^ (m + 1)) v : V) = 0 := by rw [hm_zero]; rfl
          rw [← h_coe, ← h_eq]
          rfl
      obtain ⟨w, hw_ne, hw_ker⟩ := h_has_eig
      rw [Module.End.hasEigenvalue_iff]
      intro h_bot
      have hw_mem : w ∈ T.eigenspace lam := by
        rw [Module.End.mem_eigenspace_iff]
        have : T w - lam • w = 0 := hw_ker
        exact sub_eq_zero.mp this
      rw [h_bot, Submodule.mem_bot] at hw_mem
      exact hw_ne hw_mem
    · intro h_eig h_bot
      rw [Module.End.hasEigenvalue_iff] at h_eig
      apply h_eig
      apply le_antisymm _ bot_le
      calc
        T.eigenspace lam ≤ T.maxGenEigenspace lam := by
          intro v hv
          rw [Module.End.mem_eigenspace_iff] at hv
          rw [Module.End.mem_maxGenEigenspace]
          refine ⟨1, ?_⟩
          simp [LinearMap.sub_apply, LinearMap.smul_apply, hv]
        _ = ⊥ := h_bot
  -- The set of eigenvalues is finite because `T.maxGenEigenspace` is independent in a
  -- finite-dimensional space.
  have h_fin : {lam : ℂ | T.HasEigenvalue lam}.Finite := by
    by_contra h_inf
    have : Infinite {lam : ℂ // T.HasEigenvalue lam} := Set.infinite_coe_iff.mpr h_inf
    have h_ind_sub : iSupIndep (fun x : {lam : ℂ // T.HasEigenvalue lam} =>
        T.maxGenEigenspace x.val) := h_indep.comp Subtype.val_injective
    let t : Finset {lam : ℂ // T.HasEigenvalue lam} :=
      (Infinite.exists_subset_card_eq {lam : ℂ // T.HasEigenvalue lam}
        (Module.finrank ℂ V + 1)).choose
    have h_card : t.card = Module.finrank ℂ V + 1 :=
      (Infinite.exists_subset_card_eq {lam : ℂ // T.HasEigenvalue lam}
        (Module.finrank ℂ V + 1)).choose_spec
    have h_le : ∑ x ∈ t, Module.finrank ℂ (T.maxGenEigenspace x.val) ≤ Module.finrank ℂ V := by
      have h_ind_t : iSupIndep (fun x : t => T.maxGenEigenspace x.val.val) :=
        h_ind_sub.comp Subtype.val_injective
      have h_inj : Function.Injective (DirectSum.coeLinearMap
          (fun x : t => T.maxGenEigenspace x.val.val)) := by
        rw [injective_iff_map_eq_zero]
        intro f hf
        ext x
        have h_disj := iSupIndep_def.mp h_ind_t x
        have h_sum_eq : (f x : V) + ∑ y ∈ Finset.univ.erase x, (f y : V) = 0 := by
          have h_coe : DirectSum.coeLinearMap (fun x : t => T.maxGenEigenspace x.val.val) f =
              ∑ y : t, (f y : V) := by
            conv_lhs => rw [← DirectSum.sum_univ_of f]
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro y _
            exact DirectSum.coeLinearMap_of (fun x : t => T.maxGenEigenspace x.val.val) y (f y)
          rw [h_coe] at hf
          rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hf
        have h_mem_sup : (f x : V) ∈ ⨆ (j : t) (_ : j ≠ x), T.maxGenEigenspace j.val.val := by
          have h_neg : (f x : V) = - ∑ y ∈ Finset.univ.erase x, (f y : V) :=
            eq_neg_of_add_eq_zero_left h_sum_eq
          rw [h_neg]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro y hy
          have h_ne : y ≠ x := (Finset.mem_erase.mp hy).1
          exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem h_ne (f y).property)
        have h_zero : (f x : V) = 0 :=
          (Submodule.mem_bot ℂ).mp (h_disj.le_bot ⟨(f x).property, h_mem_sup⟩)
        exact by simpa using h_zero
      have h_sub : Module.finrank ℂ
          (DirectSum t (fun x : t => T.maxGenEigenspace x.val.val)) ≤
          Module.finrank ℂ V := LinearMap.finrank_le_finrank_of_injective h_inj
      rw [Module.finrank_directSum] at h_sub
      exact (Finset.sum_attach t (fun x => Module.finrank ℂ (T.maxGenEigenspace x.val))) ▸ h_sub
    have h_ge : t.card ≤ ∑ x ∈ t, Module.finrank ℂ (T.maxGenEigenspace x.val) := by
      calc
        t.card = ∑ _x ∈ t, 1 := by simp
        _ ≤ ∑ x ∈ t, Module.finrank ℂ (T.maxGenEigenspace x.val) := by
          apply Finset.sum_le_sum
          intro x _
          exact Nat.pos_of_ne_zero (fun h0 =>
            (h_ne_bot_iff x.val).mpr x.property ((Submodule.finrank_eq_zero).mp h0))
    omega
  let s : Finset ℂ := h_fin.toFinset
  have hs_mem : ∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam := by
    intro lam
    simp [s]
  -- Part 1: Direct-sum decomposition indexed by `s`.
  have h_indep_s : iSupIndep (fun lam : s => T.maxGenEigenspace (lam : ℂ)) :=
    h_indep.comp Subtype.val_injective
  have h_sup_s : (⨆ lam : s, T.maxGenEigenspace (lam : ℂ)) = ⊤ := by
    apply le_antisymm le_top
    rw [← h_sup]
    apply iSup_le
    intro lam
    by_cases hlam : lam ∈ s
    · exact le_iSup (fun x : s => T.maxGenEigenspace (x : ℂ)) ⟨lam, hlam⟩
    · have h_bot : T.maxGenEigenspace lam = ⊥ := by
        by_contra h_ne
        exact hlam ((hs_mem lam).mpr ((h_ne_bot_iff lam).mp h_ne))
      rw [h_bot]
      exact bot_le
  -- Part 2: Properties of each generalized eigenspace `G(lam, T)` for `lam ∈ s`.
  have h_part2 : ∀ lam ∈ s,
      T.maxGenEigenspace lam ≠ ⊥ ∧
      (∀ v ∈ T.maxGenEigenspace lam, T v ∈ T.maxGenEigenspace lam) ∧
      IsNilpotent
        ((T - lam • (1 : Module.End ℂ V)).restrict
          (shifted_mapsTo_maxGenEigenspace T lam lam)) ∧
      (∀ mu : ℂ, mu ≠ lam →
        Function.Bijective
          ((T - mu • (1 : Module.End ℂ V)).restrict
            (shifted_mapsTo_maxGenEigenspace T lam mu))) := by
    intro lam hlam
    refine ⟨(h_ne_bot_iff lam).mpr ((hs_mem lam).mp hlam), ?_, ?_, ?_⟩
    · intro v hv
      have h_sh := shifted_mapsTo_maxGenEigenspace T lam 0 v hv
      simpa using h_sh
    · exact (restriction_shifted_nilpotent T lam).1
    · intro mu hmu
      exact restriction_shifted_bijective T lam mu hmu
  -- Part 3: Dimension sum identity.
  have h_dim : Module.finrank ℂ V = ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam) := by
    have h_internal : DirectSum.IsInternal (fun lam : s => T.maxGenEigenspace (lam : ℂ)) :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h_indep_s h_sup_s
    have h_equiv := LinearEquiv.ofBijective (DirectSum.coeLinearMap
      (fun lam : s => T.maxGenEigenspace (lam : ℂ))) h_internal
    have h_finrank : Module.finrank ℂ V =
        Module.finrank ℂ (DirectSum s (fun lam : s => T.maxGenEigenspace (lam : ℂ))) :=
      h_equiv.symm.finrank_eq
    rw [h_finrank, Module.finrank_directSum]
    exact Finset.sum_attach s (fun lam => Module.finrank ℂ (T.maxGenEigenspace lam))
  exact ⟨s, hs_mem, ⟨h_indep_s, h_sup_s⟩, h_part2, h_dim⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `generalized_eigenspace_decomposition` are jointly
satisfiable on the non-trivial space `Fin 2 → ℂ` with the operator
`T(x₁, x₂) = (x₁ + x₂, 2 x₂)`, whose distinct eigenvalues are `1` and `2`.
-/
lemma generalized_eigenspace_decomposition_witness :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ)),
      T ≠ 0 ∧
      T.HasEigenvalue 1 ∧
      T.HasEigenvalue 2 ∧
      (∃ s : Finset ℂ,
        (∀ lam : ℂ, lam ∈ s ↔ T.HasEigenvalue lam) ∧
        (iSupIndep (fun lam : s => T.maxGenEigenspace (lam : ℂ)) ∧
          (⨆ lam : s, T.maxGenEigenspace (lam : ℂ)) = ⊤) ∧
        Module.finrank ℂ (Fin 2 → ℂ) =
          ∑ lam ∈ s, Module.finrank ℂ (T.maxGenEigenspace lam)) := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun x => ![x 0 + x 1, 2 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have h_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f => f ![1, 0] 0) h0
    simp [T] at h1
  have h_e1 : T.HasEigenvalue 1 := by
    rw [Module.End.hasEigenvalue_iff]
    intro h_bot
    have h_mem : (![1, 0] : Fin 2 → ℂ) ∈ T.eigenspace 1 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> simp [T]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h1 := congrArg (fun v => v 0) h_mem
    norm_num at h1
  have h_e2 : T.HasEigenvalue 2 := by
    rw [Module.End.hasEigenvalue_iff]
    intro h_bot
    have h_mem : (![1, 1] : Fin 2 → ℂ) ∈ T.eigenspace 2 := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i
      · simp [T]; ring
      · simp [T]
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h1 := congrArg (fun v => v 0) h_mem
    norm_num at h1
  obtain ⟨s, hs_mem, h_decomp, _, h_dim⟩ := generalized_eigenspace_decomposition T
  exact ⟨T, h_ne, h_e1, h_e2, ⟨s, hs_mem, h_decomp, h_dim⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.generalized_eigenspace_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_decomposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.generalized_eigenspace_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_eigenspace_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
