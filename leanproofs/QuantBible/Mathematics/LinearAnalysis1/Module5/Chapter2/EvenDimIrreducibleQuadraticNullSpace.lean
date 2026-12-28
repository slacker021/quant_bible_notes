import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Even-Dimensionality of Irreducible Quadratic Null Spaces over `ℝ`

Formalizes the proof that for any linear operator `T` on a finite-dimensional real vector space
and real scalars `b, c` with `b ^ 2 < 4 * c`, the null space `ker (T ^ 2 + b • T + c • 1)`
has even dimension.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

/--
If `T : Module.End ℝ V` is a linear operator on a finite-dimensional real vector space `V`
and `b, c : ℝ` satisfy `b ^ 2 < 4 * c`, then the null space `ker (T ^ 2 + b • T + c • 1)`
has even dimension.
-/
theorem even_finrank_ker_irreducible_quadratic
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V) (b c : ℝ) (hb : b ^ 2 < 4 * c) :
    Even (Module.finrank ℝ (LinearMap.ker (T ^ 2 + b • T + c • (1 : Module.End ℝ V)))) := by
  let pT : Module.End ℝ V := T ^ 2 + b • T + c • (1 : Module.End ℝ V)
  let N : Submodule ℝ V := LinearMap.ker pT
  -- Step 1: N is invariant under T
  have hN_inv : ∀ v ∈ N, T v ∈ N := by
    intro v hv
    change pT (T v) = 0
    have hvp : pT v = 0 := hv
    have hcomm : pT (T v) = T (pT v) := by
      simp [pT, pow_two, map_add, map_smul]
    rw [hcomm, hvp, map_zero]
  -- Restrict T to N
  let S : Module.End ℝ N := T.restrict hN_inv
  have hS_quad : ∀ v : N, S (S v) + b • S v + c • v = 0 := by
    intro v
    apply Subtype.ext
    have hv : pT v.val = 0 := v.property
    change T (T v.val) + b • T v.val + c • v.val = 0
    simpa [pT, pow_two, mul_apply_eq_comp] using hv
  -- Step 2: S has no real eigenvalues
  have hno_eig : ∀ (v : N) (μ : ℝ), S v = μ • v → v = 0 := by
    intro v μ hμ
    have hq := hS_quad v
    rw [hμ, map_smul, hμ, smul_smul] at hq
    have hcomb : (μ ^ 2 + b * μ + c) • v = 0 := by
      have : (μ * μ) • v + b • μ • v + c • v = (μ ^ 2 + b * μ + c) • v := by
        rw [smul_smul, ← add_smul, ← add_smul]
        congr 1
        ring
      rw [← this]
      exact hq
    have hpos : 0 < μ ^ 2 + b * μ + c := by
      have hsq : μ ^ 2 + b * μ + c = (μ + b / 2) ^ 2 + (c - b ^ 2 / 4) := by ring
      rw [hsq]
      have h1 : 0 ≤ (μ + b / 2) ^ 2 := sq_nonneg _
      have h2 : 0 < c - b ^ 2 / 4 := by linarith
      linarith
    exact (smul_eq_zero.mp hcomb).resolve_left (ne_of_gt hpos)
  -- Helper: no 1-dimensional S-invariant subspace of N
  have hno_dim_one : ∀ K : Submodule ℝ N, (∀ v ∈ K, S v ∈ K) → Module.finrank ℝ K ≠ 1 := by
    intro K hK_inv hdim1
    have hne : K ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim1
      exact zero_ne_one hdim1
    obtain ⟨u, huK, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan_le : Submodule.span ℝ {u} ≤ K := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact huK
    have hdim_span : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
      finrank_span_singleton hu_ne
    have hspan_eq : Submodule.span ℝ {u} = K :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hdim_span, hdim1])
    have hSu : S u ∈ Submodule.span ℝ {u} := by
      rw [hspan_eq]
      exact hK_inv u huK
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hSu
    exact hu_ne (hno_eig u μ hμ.symm)
  -- Step 3: Maximality argument for even-dimensional S-invariant subspaces of N
  classical
  let P : ℕ → Prop := fun d =>
    ∃ U : Submodule ℝ N, (∀ v ∈ U, S v ∈ U) ∧ Even (Module.finrank ℝ U) ∧ Module.finrank ℝ U = d
  let F : Finset ℕ := (Finset.range (Module.finrank ℝ N + 1)).filter (fun d => P d)
  have h0_mem : 0 ∈ F := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_pos _, ⊥, ?_, ?_, finrank_bot ℝ N⟩
    · intro v hv
      rw [(Submodule.mem_bot ℝ).mp hv, map_zero]
      exact Submodule.zero_mem ⊥
    · rw [finrank_bot]
      exact ⟨0, rfl⟩
  have hF_nonempty : F.Nonempty := ⟨0, h0_mem⟩
  let d : ℕ := F.max' hF_nonempty
  have hd_mem : d ∈ F := Finset.max'_mem F hF_nonempty
  have hd_P : P d := (Finset.mem_filter.mp hd_mem).2
  obtain ⟨U, hU_inv, hU_even, hU_dim⟩ := hd_P
  -- Show U = ⊤
  have hU_top : U = ⊤ := by
    by_contra hne_top
    have hex_w : ∃ w : N, w ∉ U := by
      by_contra h
      push Not at h
      exact hne_top (eq_top_iff.mpr (fun w _ => h w))
    obtain ⟨w, hw_not_U⟩ := hex_w
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0] at hw_not_U
      exact hw_not_U U.zero_mem
    let W : Submodule ℝ N := Submodule.span ℝ {w, S w}
    -- 1. S-invariance of W
    have hW_inv : ∀ v ∈ W, S v ∈ W := by
      intro v hv
      have hsub : W ≤ Submodule.comap S W := by
        rw [Submodule.span_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with hx | hx <;> rw [hx]
        · change S w ∈ W
          exact Submodule.subset_span (by simp)
        · change S (S w) ∈ W
          have hq := hS_quad w
          have hSS : S (S w) = -(b • S w + c • w) := eq_neg_of_add_eq_zero_left (by
            simpa [add_assoc] using hq)
          rw [hSS]
          exact W.neg_mem (W.add_mem
            (W.smul_mem b (Submodule.subset_span (by simp)))
            (W.smul_mem c (Submodule.subset_span (by simp))))
      exact hsub hv
    -- 2. finrank W = 2
    have hW_le2 : Module.finrank ℝ W ≤ 2 := by
      calc
        Module.finrank ℝ W ≤ ({w, S w} : Finset N).card := by
          simpa [W] using finrank_span_le_card ({w, S w} : Set N)
        _ ≤ 2 := by
          exact Finset.card_le_two
    have hW_ne0 : Module.finrank ℝ W ≠ 0 := by
      intro h0
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hwW : w ∈ W := Submodule.subset_span (by simp)
      rw [hbot, Submodule.mem_bot] at hwW
      exact hw_ne hwW
    have hW_ne1 : Module.finrank ℝ W ≠ 1 := hno_dim_one W hW_inv
    have hW_dim : Module.finrank ℝ W = 2 := by omega
    -- 3. finrank (U ⊓ W) = 0
    have hUW_inv : ∀ v ∈ U ⊓ W, S v ∈ U ⊓ W := fun v hv => ⟨hU_inv v hv.1, hW_inv v hv.2⟩
    have hUW_le2 : Module.finrank ℝ (U ⊓ W : Submodule ℝ N) ≤ 2 := by
      rw [← hW_dim]
      exact Submodule.finrank_mono inf_le_right
    have hUW_ne2 : Module.finrank ℝ (U ⊓ W : Submodule ℝ N) ≠ 2 := by
      intro h2
      have hEq : U ⊓ W = W :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h2, hW_dim])
      have hwW : w ∈ W := Submodule.subset_span (by simp)
      rw [← hEq] at hwW
      exact hw_not_U hwW.1
    have hUW_ne1 : Module.finrank ℝ (U ⊓ W : Submodule ℝ N) ≠ 1 :=
      hno_dim_one (U ⊓ W) hUW_inv
    have hUW_dim : Module.finrank ℝ (U ⊓ W : Submodule ℝ N) = 0 := by omega
    -- 4. U ⊔ W is S-invariant of even dimension d + 2 > d
    have hsup_inv : ∀ v ∈ U ⊔ W, S v ∈ U ⊔ W := by
      intro v hv
      obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add]
      exact Submodule.add_mem_sup (hU_inv u hu) (hW_inv z hz)
    have hsup_dim : Module.finrank ℝ (U ⊔ W : Submodule ℝ N) = d + 2 := by
      have hform := Submodule.finrank_sup_add_finrank_inf_eq U W
      rw [hU_dim, hW_dim, hUW_dim] at hform
      omega
    have hsup_even : Even (Module.finrank ℝ (U ⊔ W : Submodule ℝ N)) := by
      rw [hsup_dim]
      obtain ⟨k, hk⟩ := hU_even
      exact ⟨k + 1, by omega⟩
    have hsup_mem_F : d + 2 ∈ F := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, U ⊔ W, hsup_inv, hsup_even, hsup_dim⟩
      have hle := Submodule.finrank_le (U ⊔ W)
      omega
    have hle_max : d + 2 ≤ d := Finset.le_max' F (d + 2) hsup_mem_F
    omega
  -- Conclude finrank N is even
  change Even (Module.finrank ℝ N)
  rw [← finrank_top ℝ N, ← hU_top]
  exact hU_even

/-- Explicit witness on `ℝ × ℝ` with `T(x, y) = (-y, x)`, `b = 0`, `c = 1`. -/
theorem even_finrank_ker_irreducible_quadratic_witness :
    let T : Module.End ℝ (ℝ × ℝ) :=
      { toFun := fun p => (-p.2, p.1)
        map_add' := by intro p q; ext <;> simp [add_comm]
        map_smul' := by intro r p; ext <;> simp }
    (0 : ℝ) ^ 2 < 4 * 1 ∧
      Even (Module.finrank ℝ
        (LinearMap.ker (T ^ 2 + (0 : ℝ) • T + (1 : ℝ) • (1 : Module.End ℝ (ℝ × ℝ))))) := by
  intro T
  have hb : (0 : ℝ) ^ 2 < 4 * 1 := by norm_num
  exact ⟨hb, even_finrank_ker_irreducible_quadratic T 0 1 hb⟩

end QuantBible.LinearAnalysis1.Module5.Chapter2

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.even_finrank_ker_irreducible_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.LinearAnalysis1.Module5.Chapter2.even_finrank_ker_irreducible_quadratic
