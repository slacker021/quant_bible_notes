-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8, Chapter 3 - Characteristic and Minimal Polynomials
# Target: Theorem: Nilpotent Chain Basis Decomposition
# Markdown Proof: [[Proof of Nilpotent Chain Basis Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 8
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Generalized to an arbitrary field `𝔽` and finite-dimensional `𝔽`-vector
  space `V` with canonical Mathlib typeclasses `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`. Every mathematical premise mirrors the Markdown statement block
  1-to-1.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter3

open Submodule Module

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that the restriction of a nilpotent endomorphism `N` to its range preserves powers.
-/
private lemma range_restrict_pow_apply
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (N : Module.End 𝔽 V) (ℓ : ℕ) (u : LinearMap.range N) :
    (((N.restrict (p := LinearMap.range N) (q := LinearMap.range N)
      (fun (x : V) (_ : x ∈ LinearMap.range N) => ⟨x, rfl⟩)) ^ ℓ) u : V) =
      (N ^ ℓ) (u : V) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change N (((N.restrict (p := LinearMap.range N) (q := LinearMap.range N)
      (fun (x : V) (_ : x ∈ LinearMap.range N) => ⟨x, rfl⟩)) ^ ℓ) u : V) =
      N ((N ^ ℓ) (u : V))
    rw [ih]

/--
Establishes that a nilpotent endomorphism on a finite-dimensional space has strictly smaller
range dimension than the ambient space whenever the space is nontrivial.
-/
private lemma finrank_range_lt_of_isNilpotent
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (N : Module.End 𝔽 V) (h_nil : IsNilpotent N) (h_ne : N ≠ 0) :
    Module.finrank 𝔽 (LinearMap.range N) < Module.finrank 𝔽 V := by
  have h_ker_pos : 0 < Module.finrank 𝔽 (LinearMap.ker N) := by
    classical
    obtain ⟨m, hm⟩ := h_nil
    -- Find the smallest positive m with N^m = 0
    have h_ex : ∃ r : ℕ, N ^ r = 0 := ⟨m, hm⟩
    let r := Nat.find h_ex
    have hr_spec : N ^ r = 0 := Nat.find_spec h_ex
    have hr_ne_zero : r ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hr_spec
      apply h_ne
      have : (1 : Module.End 𝔽 V) = 0 := hr_spec
      calc N = N * 1 := (mul_one N).symm
        _ = N * 0 := by rw [this]
        _ = 0 := mul_zero N
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne_zero
    have h_prev_ne : N ^ (r - 1) ≠ 0 :=
      Nat.find_min h_ex (Nat.sub_lt hr_pos Nat.one_pos)
    have h_vec : ∃ x : V, (N ^ (r - 1)) x ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply h_prev_ne
      ext x
      exact h_all x
    obtain ⟨x, hx⟩ := h_vec
    have h_in_ker : (N ^ (r - 1)) x ∈ LinearMap.ker N := by
      rw [LinearMap.mem_ker]
      have : (N * N ^ (r - 1)) x = (N ^ r) x := by
        rw [← pow_succ', Nat.sub_add_cancel hr_pos]
      simpa [hr_spec] using this
    have h_nt : Nontrivial (LinearMap.ker N) :=
      ⟨⟨⟨(N ^ (r - 1)) x, h_in_ker⟩, 0, by intro h; exact hx (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have h_rn := LinearMap.finrank_range_add_finrank_ker N
  omega

/--
Constructs the nilpotent chain basis decomposition by strong induction on `n = finrank 𝔽 V`.
-/
private lemma nilpotent_chain_basis_aux
    {𝔽 : Type*} [Field 𝔽] :
    ∀ n : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V],
      Module.finrank 𝔽 V = n →
      ∀ (N : Module.End 𝔽 V), IsNilpotent N →
      ∃ (q : ℕ) (k : Fin q → ℕ) (w : Fin q → V),
        (1 ≤ n → 1 ≤ q) ∧
        Antitone k ∧
        (∀ i, 1 ≤ k i) ∧
        (∑ i, k i = n) ∧
        (∀ i, w i ≠ 0) ∧
        (∀ i, (N ^ k i) (w i) = 0) ∧
        (∀ i, (N ^ (k i - 1)) (w i) ≠ 0) ∧
        (∃ b : Basis ((i : Fin q) × Fin (k i)) 𝔽 V,
          ∀ p, b p = (N ^ (k p.1 - 1 - p.2.val)) (w p.1)) ∧
        (∃ bk : Basis (Fin q) 𝔽 (LinearMap.ker N),
          ∀ i, (bk i : V) = (N ^ (k i - 1)) (w i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim N h_nil
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨0, Fin.elim0, Fin.elim0, by intro h; omega, ?_, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · refine ⟨Basis.mk (v := fun p : (i : Fin 0) × Fin (Fin.elim0 i) => (p.1.elim0 : V))
          (linearIndependent_empty_type) ?_, fun p => p.1.elim0⟩
        intro x _
        exact (Subsingleton.elim x 0) ▸ Submodule.zero_mem _
      · refine ⟨Basis.mk (v := fun i : Fin 0 => (i.elim0 : LinearMap.ker N))
          (linearIndependent_empty_type) ?_, fun i => i.elim0⟩
        intro x _
        exact (Subsingleton.elim x 0) ▸ Submodule.zero_mem _
    · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hN0 : N = 0
      · subst hN0
        let bV : Basis (Fin n) 𝔽 V := Module.finBasisOfFinrankEq 𝔽 V hdim
        let k : Fin n → ℕ := fun _ => 1
        let w : Fin n → V := fun i => bV i
        refine ⟨n, k, w, fun _ => hn_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i j _; simp [k]
        · intro i; simp [k]
        · simp [k]
        · intro i; exact bV.ne_zero i
        · intro i; simp [k]
        · intro i; simpa [k] using bV.ne_zero i
        · let e : ((i : Fin n) × Fin (k i)) ≃ Fin n :=
            { toFun := fun p => p.1
              invFun := fun i => ⟨i, ⟨0, Nat.one_pos⟩⟩
              left_inv := fun ⟨i, j⟩ => by
                have hj : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
                subst hj; rfl
              right_inv := fun _ => rfl }
          refine ⟨bV.reindex e.symm, ?_⟩
          intro p
          simp [e, k, w]
        · have hker_top : LinearMap.ker (0 : Module.End 𝔽 V) = ⊤ := LinearMap.ker_zero
          let bk : Basis (Fin n) 𝔽 (LinearMap.ker (0 : Module.End 𝔽 V)) :=
            bV.map (LinearEquiv.ofTop (LinearMap.ker (0 : Module.End 𝔽 V)) hker_top).symm
          refine ⟨bk, ?_⟩
          intro i
          simp [bk, k, w]
      · -- Inductive case: N ≠ 0
        let U := LinearMap.range N
        have hU_lt : Module.finrank 𝔽 U < n := by
          rw [← hdim]
          exact finrank_range_lt_of_isNilpotent N h_nil hN0
        have hU_pos : 1 ≤ Module.finrank 𝔽 U := by
          have h_vec : ∃ x : V, N x ≠ 0 := by
            by_contra h_all
            push Not at h_all
            apply hN0
            ext x
            exact h_all x
          obtain ⟨x, hx⟩ := h_vec
          have : Nontrivial U := ⟨⟨⟨N x, ⟨x, rfl⟩⟩, 0, fun h => hx (congr_arg Subtype.val h)⟩⟩
          exact Module.finrank_pos
        let NU : Module.End 𝔽 U := N.restrict (p := U) (q := U) (fun x _ => ⟨x, rfl⟩)
        have hNU_nil : IsNilpotent NU := by
          obtain ⟨m, hm⟩ := h_nil
          refine ⟨m, ?_⟩
          ext u
          rw [range_restrict_pow_apply N m u, hm]
          rfl
        obtain ⟨s, p, u, hs_pos_fn, hp_anti, hp_pos, hp_sum, hu_ne, hu_kill, hu_prev_ne,
          ⟨bU, hbU⟩, _⟩ :=
          ih (Module.finrank 𝔽 U) hU_lt U rfl NU hNU_nil
        have hs_pos : 1 ≤ s := hs_pos_fn hU_pos
        -- Lift each u_j ∈ range N to w_j ∈ V with N w_j = u_j
        have h_lift : ∀ j : Fin s, ∃ w : V, N w = (u j : V) := fun j => (u j).property
        choose w_left hw_left using h_lift
        -- Convert NU power identities to N power identities on V
        have h_pow_kill : ∀ j : Fin s, (N ^ (p j + 1)) (w_left j) = 0 := by
          intro j
          rw [pow_succ, mul_apply_eq_comp, hw_left j, ← range_restrict_pow_apply N (p j) (u j), hu_kill j]
          rfl
        have h_pow_prev_ne : ∀ j : Fin s, (N ^ p j) (w_left j) ≠ 0 := by
          intro j
          have h_eq : (N ^ p j) (w_left j) = (N ^ (p j - 1)) (u j : V) := by
            conv_lhs => rw [← Nat.sub_add_cancel (hp_pos j), pow_succ, mul_apply_eq_comp, hw_left j]
          rw [h_eq, ← range_restrict_pow_apply N (p j - 1) (u j)]
          intro h
          exact hu_prev_ne j (Subtype.ext h)
        have hw_left_ne : ∀ j : Fin s, w_left j ≠ 0 := by
          intro j hj
          apply h_pow_prev_ne j
          rw [hj, map_zero]
        -- Terminal vectors of lifted chains lie in ker N and are linearly independent
        let term : Fin s → LinearMap.ker N := fun j =>
          ⟨(N ^ p j) (w_left j), by
            rw [LinearMap.mem_ker]
            have := h_pow_kill j
            rw [pow_succ', mul_apply_eq_comp] at this
            exact this⟩
        have h_term_li : LinearIndependent 𝔽 term := by
          have h_emb : ∀ j : Fin s, (term j : V) = (bU ⟨j, ⟨0, hp_pos j⟩⟩ : V) := by
            intro j
            rw [hbU]
            simp only [Nat.sub_zero]
            have h_eq : (N ^ p j) (w_left j) = (N ^ (p j - 1)) (u j : V) := by
              conv_lhs => rw [← Nat.sub_add_cancel (hp_pos j), pow_succ, mul_apply_eq_comp, hw_left j]
            rw [show (term j : V) = (N ^ p j) (w_left j) from rfl, h_eq,
              range_restrict_pow_apply N (p j - 1) (u j)]
          have h_inj : Function.Injective (fun j : Fin s => (⟨j, ⟨0, hp_pos j⟩⟩ : (i : Fin s) × Fin (p i))) := by
            intro j₁ j₂ hj
            exact congr_arg Sigma.fst hj
          have h_li_V : LinearIndependent 𝔽 (fun j : Fin s => (term j : V)) := by
            have h1 := (bU.linearIndependent.map' U.subtype U.ker_subtype).comp _ h_inj
            convert h1 using 1
            ext j
            exact h_emb j
          exact LinearIndependent.of_comp (LinearMap.ker N).subtype h_li_V
        -- Extend term to a basis of ker N via a complementary submodule
        let S_term : Submodule 𝔽 (LinearMap.ker N) := Submodule.span 𝔽 (Set.range term)
        obtain ⟨T_comp, hST_compl⟩ := Submodule.exists_isCompl S_term
        let t := Module.finrank 𝔽 T_comp
        let bT : Basis (Fin t) 𝔽 T_comp := Module.finBasis 𝔽 T_comp
        let z : Fin t → LinearMap.ker N := fun i => (bT i : LinearMap.ker N)
        have h_card_S : Module.finrank 𝔽 S_term = s := by
          have bS := Basis.span h_term_li
          rw [Module.finrank_eq_card_basis bS, Fintype.card_fin]
        have h_st : s + t = Module.finrank 𝔽 (LinearMap.ker N) := by
          rw [← h_card_S]
          exact Submodule.finrank_add_eq_of_isCompl hST_compl
        let q := s + t
        let k : Fin q → ℕ := fun i =>
          if hi : i.val < s then p ⟨i.val, hi⟩ + 1 else 1
        let w : Fin q → V := fun i =>
          if hi : i.val < s then w_left ⟨i.val, hi⟩ else (z ⟨i.val - s, by omega⟩ : V)
        -- Assemble all properties
        have hk_anti : Antitone k := by
          intro i₁ i₂ hij
          dsimp only [k]
          split_ifs with h2 h1 h1
          · exact Nat.add_le_add_right (hp_anti (show (⟨i₁.val, h1⟩ : Fin s) ≤ ⟨i₂.val, h2⟩ from hij)) 1
          · omega
          · exact Nat.le_add_left 1 (p ⟨i₁.val, h1⟩)
          · exact le_rfl
        have hk_pos : ∀ i : Fin q, 1 ≤ k i := by
          intro i; dsimp only [k]; split_ifs <;> omega
        have hk_sum : ∑ i : Fin q, k i = n := by
          rw [show (∑ i : Fin q, k i) = ∑ i : Fin (s + t), k i from rfl, Fin.sum_univ_add]
          have h_left : ∑ j : Fin s, k (Fin.castAdd t j) = ∑ j : Fin s, (p j + 1) := by
            apply Finset.sum_congr rfl; intro j _; simp [k]
          have h_right : ∑ i : Fin t, k (Fin.natAdd s i) = t := by
            have : ∀ i : Fin t, k (Fin.natAdd s i) = 1 := by
              intro i; dsimp only [k]; split_ifs with h
              · exfalso; exact absurd h (by simp [Fin.natAdd])
              · rfl
            simp [this]
          rw [h_left, h_right, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            smul_eq_mul, mul_one, hp_sum]
          have h_rn := LinearMap.finrank_range_add_finrank_ker N
          rw [hdim] at h_rn
          dsimp only [U] at *
          omega
        have h_combined_ker_li : LinearIndependent 𝔽
            (fun i : Fin q => (⟨(N ^ (k i - 1)) (w i), by
              rw [LinearMap.mem_ker]
              dsimp only [k, w]
              split_ifs with hi
              · have := h_pow_kill ⟨i.val, hi⟩
                rw [Nat.add_sub_cancel, pow_succ', mul_apply_eq_comp] at *
                exact this
              · simp⟩ : LinearMap.ker N)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          rw [show (∑ i : Fin q, c i • _) = ∑ i : Fin (s + t), c i • _ from rfl,
            Fin.sum_univ_add] at hc
          have h_in_S : (∑ j : Fin s, c (Fin.castAdd t j) • term j) ∈ S_term :=
            Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          have h_in_T : (∑ i : Fin t, c (Fin.natAdd s i) • z i) ∈ T_comp :=
            Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bT i).property
          have hc_eq : (∑ j : Fin s, c (Fin.castAdd t j) • term j) +
              (∑ i : Fin t, c (Fin.natAdd s i) • z i) = 0 := by
            convert hc using 1
            congr 1
            · apply Finset.sum_congr rfl; intro j _
              congr 1; ext; simp [k, w, term]
            · apply Finset.sum_congr rfl; intro i _
              congr 1; ext; simp [k, w]
          have hS_zero : ∑ j : Fin s, c (Fin.castAdd t j) • term j = 0 := by
            have hmem : (∑ j : Fin s, c (Fin.castAdd t j) • term j) ∈ S_term ⊓ T_comp := by
              refine ⟨h_in_S, ?_⟩
              have := eq_neg_of_add_eq_zero_left hc_eq
              rw [this]
              exact T_comp.neg_mem h_in_T
            rwa [hST_compl.inf_eq_bot, Submodule.mem_bot] at hmem
          have hT_zero : ∑ i : Fin t, c (Fin.natAdd s i) • z i = 0 := by
            rw [hS_zero, zero_add] at hc_eq; exact hc_eq
          have hc_left := Fintype.linearIndependent_iff.mp h_term_li _ hS_zero
          have hc_right := Fintype.linearIndependent_iff.mp
            (bT.linearIndependent.map' T_comp.subtype T_comp.ker_subtype) _ hT_zero
          intro i
          by_cases hi : i.val < s
          · have := hc_left ⟨i.val, hi⟩
            simpa using this
          · have := hc_right ⟨i.val - s, by omega⟩
            have hi_eq : Fin.natAdd s ⟨i.val - s, by omega⟩ = i := Fin.ext (by simp; omega)
            rwa [hi_eq] at this
        have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
        let bk : Basis (Fin q) 𝔽 (LinearMap.ker N) := by
          classical
          exact basisOfLinearIndependentOfCardEqFinrank h_combined_ker_li (by simp [q, h_st])
        have hbk : ∀ i : Fin q, (bk i : V) = (N ^ (k i - 1)) (w i) := by
          intro i
          simp [bk]
        have hw_ne : ∀ i : Fin q, w i ≠ 0 := by
          intro i
          dsimp only [w]
          split_ifs with hi
          · exact hw_left_ne ⟨i.val, hi⟩
          · intro h0
            have hbk0 : bk i = 0 := Subtype.ext (by rw [hbk i]; simp [k, w, hi, h0])
            exact bk.ne_zero i hbk0
        have hw_kill : ∀ i : Fin q, (N ^ k i) (w i) = 0 := by
          intro i
          dsimp only [k, w]
          split_ifs with hi
          · exact h_pow_kill ⟨i.val, hi⟩
          · simp
        have hw_prev_ne : ∀ i : Fin q, (N ^ (k i - 1)) (w i) ≠ 0 := by
          intro i
          intro h0
          have : bk i = 0 := Subtype.ext (by rw [hbk i, h0]; rfl)
          exact bk.ne_zero i this
        -- Show linear independence of the concatenated chain list
        let chain : ((i : Fin q) × Fin (k i)) → V :=
          fun pr => (N ^ (k pr.1 - 1 - pr.2.val)) (w pr.1)
        have h_chain_li : LinearIndependent 𝔽 chain := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          -- Apply N to hc to kill all terminal vectors and recover a combination of bU
          have hNc : N (∑ pr : (i : Fin q) × Fin (k i), c pr • chain pr) = 0 := by
            rw [hc, map_zero]
          rw [map_sum] at hNc
          -- Extract coefficients of the lower (non-terminal) vectors in each lifted chain
          let cU : ((j : Fin s) × Fin (p j)) → 𝔽 := fun pr =>
            c ⟨Fin.castAdd t pr.1, ⟨pr.2.val + 1, by
              have := pr.2.isLt
              dsimp only [k]
              split_ifs with h
              · have : (⟨(Fin.castAdd t pr.1).val, h⟩ : Fin s) = pr.1 := Fin.ext (by simp)
                rw [this]; omega
              · exfalso; apply h; exact pr.1.isLt⟩⟩
          have h_sum_U : ∑ pr : (j : Fin s) × Fin (p j), cU pr • (bU pr : V) = 0 := by
            rw [← hNc]
            symm
            rw [Fintype.sum_sigma]
            rw [show (∑ i : Fin q, ∑ r : Fin (k i), N (c ⟨i, r⟩ • chain ⟨i, r⟩)) =
              ∑ i : Fin (s + t), ∑ r : Fin (k i), N (c ⟨i, r⟩ • chain ⟨i, r⟩) from rfl,
              Fin.sum_univ_add]
            have h_tail_zero : ∑ i : Fin t, ∑ r : Fin (k (Fin.natAdd s i)),
                N (c ⟨Fin.natAdd s i, r⟩ • chain ⟨Fin.natAdd s i, r⟩) = 0 := by
              apply Finset.sum_eq_zero; intro i _
              apply Finset.sum_eq_zero; intro r _
              rw [map_smul]
              have hk1 : k (Fin.natAdd s i) = 1 := by
                dsimp only [k]; split_ifs with h
                · exfalso; exact absurd h (by simp [Fin.natAdd])
                · rfl
              have hr0 : r.val = 0 := by omega
              have h_kill : N (chain ⟨Fin.natAdd s i, r⟩) = 0 := by
                simp only [chain, hk1, hr0, Nat.sub_self, pow_zero, one_apply_eq_self]
                dsimp only [w]
                split_ifs with h
                · exfalso; exact absurd h (by simp [Fin.natAdd])
                · exact (z ⟨(Fin.natAdd s i).val - s, by simp [Fin.natAdd]⟩).property
              rw [h_kill, smul_zero]
            rw [h_tail_zero, add_zero, Fintype.sum_sigma]
            apply Finset.sum_congr rfl; intro j _
            have hkj : k (Fin.castAdd t j) = p j + 1 := by simp [k]
            rw [show (∑ r : Fin (k (Fin.castAdd t j)),
                N (c ⟨Fin.castAdd t j, r⟩ • chain ⟨Fin.castAdd t j, r⟩)) =
                ∑ r : Fin (p j + 1),
                N (c ⟨Fin.castAdd t j, Fin.cast hkj.symm r⟩ •
                  chain ⟨Fin.castAdd t j, Fin.cast hkj.symm r⟩) from
                (Fintype.sum_equiv (finCongr hkj) _ _ (fun _ => rfl))]
            rw [Fin.sum_univ_succ]
            have h0 : N (c ⟨Fin.castAdd t j, Fin.cast hkj.symm 0⟩ •
                chain ⟨Fin.castAdd t j, Fin.cast hkj.symm 0⟩) = 0 := by
              rw [map_smul]
              have h_kill : N (chain ⟨Fin.castAdd t j, Fin.cast hkj.symm 0⟩) = 0 := by
                simp only [chain, Fin.val_cast, Fin.val_zero, Nat.sub_zero, hkj,
                  Nat.add_sub_cancel]
                have : w (Fin.castAdd t j) = w_left j := by simp [w]
                rw [this]
                have := h_pow_kill j
                rw [pow_succ', mul_apply_eq_comp] at this
                exact this
              rw [h_kill, smul_zero]
            rw [h0, zero_add]
            apply Finset.sum_congr rfl; intro r _
            rw [map_smul]
            congr 1
            simp only [chain, Fin.val_cast, Fin.val_succ, hkj, Nat.add_sub_cancel]
            have hwj : w (Fin.castAdd t j) = w_left j := by simp [w]
            rw [hwj, hbU, range_restrict_pow_apply N (p j - 1 - r.val) (u j)]
            have h_exp : p j - (r.val + 1) = (p j - 1 - r.val) := by omega
            rw [h_exp]
            have : (N ^ (p j - 1 - r.val)) (N (w_left j)) = (N ^ (p j - 1 - r.val)) (u j : V) := by
              rw [hw_left j]
            rw [← this, ← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]
          have hcU_zero : ∀ pr : (j : Fin s) × Fin (p j), cU pr = 0 := by
            have h_li_U := bU.linearIndependent.map' U.subtype U.ker_subtype
            exact Fintype.linearIndependent_iff.mp h_li_U cU h_sum_U
          -- Substitute cU = 0 into hc to obtain a linear combination of the kernel basis bk
          have h_sum_ker : ∑ i : Fin q,
              c ⟨i, ⟨0, hk_pos i⟩⟩ • (bk i : V) = 0 := by
            rw [← hc]
            rw [Fintype.sum_sigma]
            apply Finset.sum_congr rfl; intro i _
            rw [hbk i]
            by_cases hi : i.val < s
            · rw [Fintype.sum_eq_single (⟨0, hk_pos i⟩ : Fin (k i))]
              · simp [chain]
              · intro r hr
                have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hr (Fin.ext h0))
                have hlt : r.val - 1 < p ⟨i.val, hi⟩ := by
                  have := r.isLt; simp only [k, hi, ↓reduceDIte] at this; omega
                have hc0 : c ⟨i, r⟩ = 0 := by
                  have := hcU_zero ⟨⟨i.val, hi⟩, ⟨r.val - 1, hlt⟩⟩
                  dsimp only [cU] at this
                  convert this using 2
                  exact Sigma.ext (Fin.ext rfl) (Fin.heq_ext_iff (by simp [k, hi]) |>.mpr (by dsimp; omega))
                rw [hc0, zero_smul]
            · have hki : k i = 1 := by simp [k, hi]
              have h_sub_sum : ∑ r : Fin (k i), c ⟨i, r⟩ • chain ⟨i, r⟩ =
                  c ⟨i, ⟨0, hk_pos i⟩⟩ • chain ⟨i, ⟨0, hk_pos i⟩⟩ := by
                rw [Fintype.sum_eq_single (⟨0, hk_pos i⟩ : Fin (k i))]
                intro r hr
                exfalso; apply hr; ext; omega
              rw [h_sub_sum]
              simp [chain]
          have h_top_zero : ∀ i : Fin q, c ⟨i, ⟨0, hk_pos i⟩⟩ = 0 := by
            have h_li_k := bk.linearIndependent.map' (LinearMap.ker N).subtype (LinearMap.ker N).ker_subtype
            exact Fintype.linearIndependent_iff.mp h_li_k (fun i => c ⟨i, ⟨0, hk_pos i⟩⟩) h_sum_ker
          intro ⟨i, r⟩
          by_cases hr0 : r.val = 0
          · have : r = ⟨0, hk_pos i⟩ := Fin.ext hr0
            rw [this]
            exact h_top_zero i
          · by_cases hi : i.val < s
            · have hlt : r.val - 1 < p ⟨i.val, hi⟩ := by
                have := r.isLt; simp only [k, hi, ↓reduceDIte] at this; omega
              have := hcU_zero ⟨⟨i.val, hi⟩, ⟨r.val - 1, hlt⟩⟩
              dsimp only [cU] at this
              have hr_eq : r.val - 1 + 1 = r.val := by omega
              convert this using 2
              exact Sigma.ext (Fin.ext rfl) (Fin.heq_ext_iff (by simp [k, hi]) |>.mpr hr_eq.symm)
            · have := r.isLt; simp only [k, hi, ↓reduceDIte] at this; omega
        have h_card : Fintype.card ((i : Fin q) × Fin (k i)) = Module.finrank 𝔽 V := by
          rw [Fintype.card_sigma]
          simp [hk_sum, hdim]
        have : Nonempty ((i : Fin q) × Fin (k i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hk_pos _⟩⟩⟩
        let b : Basis ((i : Fin q) × Fin (k i)) 𝔽 V := by
          classical
          exact basisOfLinearIndependentOfCardEqFinrank h_chain_li h_card
        have hb : ∀ pr, b pr = (N ^ (k pr.1 - 1 - pr.2.val)) (w pr.1) := by
          intro pr; simp [b, chain]
        exact ⟨q, k, w, fun _ => Nat.le_trans hs_pos (Nat.le_add_right s t),
          hk_anti, hk_pos, hk_sum, hw_ne, hw_kill, hw_prev_ne, ⟨b, hb⟩, ⟨bk, hbk⟩⟩

-- Zone 5: Primary Target Theorem

/--
Establishes the nilpotent chain basis decomposition for any nilpotent endomorphism `N` on a
finite-dimensional vector space `V` over a field `𝔽`.
-/
theorem nilpotent_chain_basis_decomposition
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (N : Module.End 𝔽 V)
    (h_nil : IsNilpotent N) :
    ∃ (q : ℕ) (k : Fin q → ℕ) (w : Fin q → V),
      (1 ≤ Module.finrank 𝔽 V → 1 ≤ q) ∧
      Antitone k ∧
      (∀ i, 1 ≤ k i) ∧
      (∑ i, k i = Module.finrank 𝔽 V) ∧
      (∀ i, w i ≠ 0) ∧
      (∀ i, (N ^ k i) (w i) = 0) ∧
      (∀ i, (N ^ (k i - 1)) (w i) ≠ 0) ∧
      (∃ b : Basis ((i : Fin q) × Fin (k i)) 𝔽 V,
        ∀ p, b p = (N ^ (k p.1 - 1 - p.2.val)) (w p.1)) ∧
      (∃ bk : Basis (Fin q) 𝔽 (LinearMap.ker N),
        ∀ i, (bk i : V) = (N ^ (k i - 1)) (w i)) :=
  nilpotent_chain_basis_aux (Module.finrank 𝔽 V) V rfl N h_nil

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `nilpotent_chain_basis_decomposition` are jointly satisfiable
by a nonzero nilpotent operator on `Fin 3 → ℝ`.
-/
lemma nilpotent_chain_basis_decomposition_witness :
    ∃ (N : Module.End ℝ (Fin 3 → ℝ)),
      IsNilpotent N ∧ N ≠ 0 ∧ Nontrivial (Fin 3 → ℝ) := by
  let N : Module.End ℝ (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 1, 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  refine ⟨N, ?_, ?_, inferInstance⟩
  · refine ⟨2, ?_⟩
    ext x i
    fin_cases i <;> simp [N, pow_two]
  · intro h0
    have := congr_arg (fun f : Module.End ℝ (Fin 3 → ℝ) => f ![0, 1, 0] 0) h0
    simp [N] at this

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.nilpotent_chain_basis_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilpotent_chain_basis_decomposition

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter3.nilpotent_chain_basis_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nilpotent_chain_basis_decomposition_witness

end QuantBible.LinearAnalysis1.Module8.Chapter3
