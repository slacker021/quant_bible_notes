module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1 — Module 2: Finite-Dimensional Vector Spaces
# Chapter: Chapter 2
# Target: Proposition 1 & Proposition 2: Concatenation of Bases for Direct Sums
# Markdown Proof: [[Proof of Concatenation of Bases for Direct Sums]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `[Field F]`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter2

public section

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

section Proposition1

/--
Proposition 1: If `V = U ⊕ W` (`IsCompl U W`), `u : Fin m → V` is a basis of `U`,
and `w : Fin n → V` is a basis of `W`, then their concatenation
`Sum.elim u w : Fin m ⊕ Fin n → V` is a basis of `V` (linearly independent and spanning `V`).
-/
theorem concat_bases_two_direct_sum
    (U W : Submodule F V)
    (h_compl : IsCompl U W)
    {m n : ℕ}
    (u : Fin m → V)
    (w : Fin n → V)
    (h_u_li : LinearIndependent F u)
    (h_u_span : Submodule.span F (Set.range u) = U)
    (h_w_li : LinearIndependent F w)
    (h_w_span : Submodule.span F (Set.range w) = W) :
    LinearIndependent F (Sum.elim u w) ∧
      Submodule.span F (Set.range (Sum.elim u w)) = ⊤ := by
  constructor
  · -- Step 2: Linear Independence
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_split :
        (∑ i : Fin m, c (Sum.inl i) • u i) +
          (∑ j : Fin n, c (Sum.inr j) • w j) = 0 := by
      simpa [Fintype.sum_sum_type] using hc
    set u_sum : V := ∑ i : Fin m, c (Sum.inl i) • u i
    set w_sum : V := ∑ j : Fin n, c (Sum.inr j) • w j
    have hu_mem : u_sum ∈ U := by
      rw [← h_u_span]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hw_mem : w_sum ∈ W := by
      rw [← h_w_span]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu_eq_neg_w : u_sum = -w_sum := eq_neg_of_add_eq_zero_left h_split
    have hu_in_W : u_sum ∈ W := by
      rw [hu_eq_neg_w]
      exact W.neg_mem hw_mem
    have hu_zero : u_sum = 0 := by
      have h_mem_inf : u_sum ∈ U ⊓ W := ⟨hu_mem, hu_in_W⟩
      rw [h_compl.inf_eq_bot] at h_mem_inf
      exact h_mem_inf
    have hw_zero : w_sum = 0 := by
      simpa [hu_zero] using h_split
    have hc_u : ∀ i : Fin m, c (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.mp h_u_li) (fun i => c (Sum.inl i)) hu_zero
    have hc_w : ∀ j : Fin n, c (Sum.inr j) = 0 :=
      (Fintype.linearIndependent_iff.mp h_w_li) (fun j => c (Sum.inr j)) hw_zero
    intro x
    cases x with
    | inl i => exact hc_u i
    | inr j => exact hc_w j
  · -- Step 1: Spanning Property
    apply top_unique
    intro v _
    have h_sup : U ⊔ W = ⊤ := h_compl.sup_eq_top
    have hv_sup : v ∈ U ⊔ W := by
      rw [h_sup]
      exact Submodule.mem_top
    rw [Submodule.mem_sup] at hv_sup
    rcases hv_sup with ⟨u_vec, hu_mem, w_vec, hw_mem, rfl⟩
    have h_sub_u : U ≤ Submodule.span F (Set.range (Sum.elim u w)) := by
      rw [← h_u_span]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    have h_sub_w : W ≤ Submodule.span F (Set.range (Sum.elim u w)) := by
      rw [← h_w_span]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inr j, rfl⟩
    exact Submodule.add_mem _ (h_sub_u hu_mem) (h_sub_w hw_mem)

/--
Non-vacuity and non-degeneracy witness for Proposition 1 using `V = ℝ × ℝ × ℝ` with
`U = {(x, y, 0)}` and `W = {(0, 0, z)}`.
-/
lemma concat_bases_two_direct_sum_witness :
    ∃ (U W : Submodule ℝ (ℝ × ℝ × ℝ)) (u : Fin 2 → ℝ × ℝ × ℝ) (w : Fin 1 → ℝ × ℝ × ℝ),
      IsCompl U W ∧
      LinearIndependent ℝ u ∧
      Submodule.span ℝ (Set.range u) = U ∧
      LinearIndependent ℝ w ∧
      Submodule.span ℝ (Set.range w) = W ∧
      U ≠ ⊥ ∧ W ≠ ⊥ := by
  let u : Fin 2 → ℝ × ℝ × ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => (1, 0, 0)
    | ⟨1, _⟩ => (0, 1, 0)
  let w : Fin 1 → ℝ × ℝ × ℝ := fun _ => (0, 0, 1)
  let U : Submodule ℝ (ℝ × ℝ × ℝ) := Submodule.span ℝ (Set.range u)
  let W : Submodule ℝ (ℝ × ℝ × ℝ) := Submodule.span ℝ (Set.range w)
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : c 0 = 0 := by
      have := congrArg Prod.fst hc
      simpa [Fin.sum_univ_two, u] using this
    have h2 : c 1 = 0 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc
      simpa [Fin.sum_univ_two, u] using this
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 = 0 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hc
      simpa [w] using this
    intro i
    fin_cases i
    exact h0
  have h_compl : IsCompl U W := by
    constructor
    · rw [disjoint_iff]
      apply le_antisymm _ bot_le
      intro x hx
      rcases hx with ⟨hxU, hxW⟩
      have hxU_third : x.2.2 = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxU
        · rintro _ ⟨i, rfl⟩
          fin_cases i <;> rfl
        · rfl
        · intro a b _ _ ha hb
          simp [ha, hb]
        · intro r a _ ha
          simp [ha]
      have hxW_fst : x.1 = 0 ∧ x.2.1 = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hxW
        · rintro _ ⟨i, rfl⟩
          fin_cases i
          exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · intro a b _ _ ha hb
          simp [ha.1, hb.1, ha.2, hb.2]
        · intro r a _ ha
          simp [ha.1, ha.2]
      apply Prod.ext
      · exact hxW_fst.1
      · apply Prod.ext
        · exact hxW_fst.2
        · exact hxU_third
    · rw [codisjoint_iff]
      apply top_unique
      rintro ⟨x, y, z⟩ _
      have hu_mem : (x, y, (0 : ℝ)) ∈ U := by
        have hsum : x • u 0 + y • u 1 = (x, y, (0 : ℝ)) := by
          ext <;> simp [u]
        rw [← hsum]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hw_mem : ((0 : ℝ), (0 : ℝ), z) ∈ W := by
        have hsmul : z • w 0 = ((0 : ℝ), (0 : ℝ), z) := by
          ext <;> simp [w]
        rw [← hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      have h_eq : (x, y, z) = (x, y, (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), z) := by
        ext <;> simp
      rw [h_eq]
      exact Submodule.add_mem_sup hu_mem hw_mem
  have hU_ne : U ≠ ⊥ := by
    intro h_bot
    have h_mem : (1, 0, (0 : ℝ)) ∈ U := Submodule.subset_span ⟨0, rfl⟩
    rw [h_bot] at h_mem
    have : (1 : ℝ) = 0 := congrArg Prod.fst h_mem
    norm_num at this
  have hW_ne : W ≠ ⊥ := by
    intro h_bot
    have h_mem : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ W := Submodule.subset_span ⟨0, rfl⟩
    rw [h_bot] at h_mem
    have : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h_mem
    norm_num at this
  exact ⟨U, W, u, w, h_compl, hu_li, rfl, hw_li, rfl, hU_ne, hW_ne⟩

end Proposition1

section Proposition2

/--
Proposition 2: If `V = V_1 ⊕ ⋯ ⊕ V_m` (`DirectSum.IsInternal V_sub`) with `m ≥ 1`,
and for each `j : Fin m`, `v j : Fin (n j) → V` is a basis of `V_sub j`, then the
concatenated family `fun ⟨j, k⟩ => v j k : (Σ j : Fin m, Fin (n j)) → V` is a basis of `V`
(linearly independent and spanning `V`).
-/
theorem concat_bases_finite_direct_sum
    {m : ℕ}
    (h_m_pos : 0 < m)
    (V_sub : Fin m → Submodule F V)
    (h_internal : DirectSum.IsInternal V_sub)
    (n : Fin m → ℕ)
    (v : ∀ j : Fin m, Fin (n j) → V)
    (h_v_li : ∀ j : Fin m, LinearIndependent F (v j))
    (h_v_span : ∀ j : Fin m, Submodule.span F (Set.range (v j)) = V_sub j) :
    LinearIndependent F (fun p : Σ j : Fin m, Fin (n j) => v p.1 p.2) ∧
      Submodule.span F (Set.range (fun p : Σ j : Fin m, Fin (n j) => v p.1 p.2)) = ⊤ := by
  let _ : 0 < m := h_m_pos
  constructor
  · -- Step 2: Linear Independence
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_sigma : ∑ j : Fin m, ∑ k : Fin (n j), c ⟨j, k⟩ • v j k = 0 := by
      simpa [Fintype.sum_sigma] using hc
    let u : ∀ j : Fin m, V_sub j := fun j =>
      ⟨∑ k : Fin (n j), c ⟨j, k⟩ • v j k, by
        rw [← h_v_span j]
        exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩
    have h_sum_zero :
        DirectSum.coeAddMonoidHom V_sub (∑ j : Fin m, DirectSum.of _ j (u j)) = 0 := by
      simpa [DirectSum.coeAddMonoidHom_of, u] using h_sigma
    have h_ds_zero : (∑ j : Fin m, DirectSum.of (fun j => V_sub j) j (u j)) = 0 :=
      h_internal.1 h_sum_zero
    have hu_zero : ∀ j : Fin m, (u j : V) = 0 := by
      intro j
      have hj := congrArg (fun d => (d j : V)) h_ds_zero
      have h_eval : (∑ i : Fin m, DirectSum.of (fun j => V_sub j) i (u i)) j = u j := by
        have h_sum_apply : ∀ (s : Finset (Fin m)),
            (∑ i ∈ s, DirectSum.of (fun j => V_sub j) i (u i)) j =
              ∑ i ∈ s, (DirectSum.of (fun j => V_sub j) i (u i)) j := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [h_sum_apply]
        rw [Finset.sum_eq_single j]
        · simp [DirectSum.of_eq_same]
        · intro i _ hij
          simp [DirectSum.of_eq_of_ne, hij.symm]
        · intro h_abs
          exact (h_abs (Finset.mem_univ j)).elim
      rw [h_eval] at hj
      exact hj
    intro p
    exact (Fintype.linearIndependent_iff.mp (h_v_li p.1))
      (fun k => c ⟨p.1, k⟩) (hu_zero p.1) p.2
  · -- Step 1: Spanning Property
    apply top_unique
    intro x _
    have h_iSup : ⨆ j : Fin m, V_sub j = ⊤ := h_internal.submodule_iSup_eq_top
    have hx_sup : x ∈ ⨆ j : Fin m, V_sub j := by
      rw [h_iSup]
      exact Submodule.mem_top
    have h_le : ⨆ j : Fin m, V_sub j ≤
        Submodule.span F (Set.range (fun p : Σ j : Fin m, Fin (n j) => v p.1 p.2)) := by
      apply iSup_le
      intro j
      rw [← h_v_span j]
      apply Submodule.span_mono
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨j, k⟩, rfl⟩
    exact h_le hx_sup

/--
Non-vacuity and non-degeneracy witness for Proposition 2 using `V = ℝ × ℝ × ℝ`
with `m = 3` coordinate axes.
-/
lemma concat_bases_finite_direct_sum_witness :
    ∃ (V_sub : Fin 3 → Submodule ℝ (ℝ × ℝ × ℝ))
      (n : Fin 3 → ℕ)
      (v : ∀ j : Fin 3, Fin (n j) → ℝ × ℝ × ℝ),
      0 < (3 : ℕ) ∧
      DirectSum.IsInternal V_sub ∧
      (∀ j : Fin 3, LinearIndependent ℝ (v j)) ∧
      (∀ j : Fin 3, Submodule.span ℝ (Set.range (v j)) = V_sub j) ∧
      (∀ j : Fin 3, V_sub j ≠ ⊥) := by
  let e : Fin 3 → ℝ × ℝ × ℝ := fun j =>
    match j with
    | ⟨0, _⟩ => (1, 0, 0)
    | ⟨1, _⟩ => (0, 1, 0)
    | ⟨2, _⟩ => (0, 0, 1)
  let V_sub : Fin 3 → Submodule ℝ (ℝ × ℝ × ℝ) := fun j =>
    Submodule.span ℝ {e j}
  let n : Fin 3 → ℕ := fun _ => 1
  let v : ∀ j : Fin 3, Fin (n j) → ℝ × ℝ × ℝ := fun j _ => e j
  have hv_li : ∀ j : Fin 3, LinearIndependent ℝ (v j) := by
    intro j
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    fin_cases j <;> fin_cases k
    · have := congrArg Prod.fst hc
      simpa [v, e] using this
    · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc
      simpa [v, e] using this
    · have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hc
      simpa [v, e] using this
  have hv_span : ∀ j : Fin 3, Submodule.span ℝ (Set.range (v j)) = V_sub j := by
    intro j
    congr 1
    ext x
    simp [v]
  have h_internal : DirectSum.IsInternal V_sub := by
    constructor
    · -- Injectivity of DirectSum.coeAddMonoidHom
      intro x y hxy
      have h_sub : DirectSum.coeAddMonoidHom V_sub (x - y) = 0 := by
        simp [hxy]
      rw [show x = y ↔ x - y = 0 from sub_eq_zero.symm]
      set d := x - y
      have h_mem0 : (d 0 : ℝ × ℝ × ℝ) ∈ V_sub 0 := (d 0).property
      have h_mem1 : (d 1 : ℝ × ℝ × ℝ) ∈ V_sub 1 := (d 1).property
      have h_mem2 : (d 2 : ℝ × ℝ × ℝ) ∈ V_sub 2 := (d 2).property
      have h0_eq : ∃ r0 : ℝ, (d 0 : ℝ × ℝ × ℝ) = (r0, 0, 0) := by
        rcases Submodule.mem_span_singleton.mp h_mem0 with ⟨r, hr⟩
        exact ⟨r, by simpa [e] using hr.symm⟩
      have h1_eq : ∃ r1 : ℝ, (d 1 : ℝ × ℝ × ℝ) = (0, r1, 0) := by
        rcases Submodule.mem_span_singleton.mp h_mem1 with ⟨r, hr⟩
        exact ⟨r, by simpa [e] using hr.symm⟩
      have h2_eq : ∃ r2 : ℝ, (d 2 : ℝ × ℝ × ℝ) = (0, 0, r2) := by
        rcases Submodule.mem_span_singleton.mp h_mem2 with ⟨r, hr⟩
        exact ⟨r, by simpa [e] using hr.symm⟩
      rcases h0_eq with ⟨r0, hr0⟩
      rcases h1_eq with ⟨r1, hr1⟩
      rcases h2_eq with ⟨r2, hr2⟩
      have h_d_eq : d =
          DirectSum.of _ 0 (d 0) + DirectSum.of _ 1 (d 1) + DirectSum.of _ 2 (d 2) := by
        refine DFinsupp.ext fun j => ?_
        fin_cases j <;> simp [DirectSum.of_eq_same, DirectSum.of_eq_of_ne]
      have h_sum : (d 0 : ℝ × ℝ × ℝ) + (d 1 : ℝ × ℝ × ℝ) + (d 2 : ℝ × ℝ × ℝ) = 0 := by
        rw [h_d_eq] at h_sub
        simpa [DirectSum.coeAddMonoidHom_of] using h_sub
      rw [hr0, hr1, hr2] at h_sum
      have hr0_z : r0 = 0 := by
        have := congrArg Prod.fst h_sum
        simpa using this
      have hr1_z : r1 = 0 := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h_sum
        simpa using this
      have hr2_z : r2 = 0 := by
        have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h_sum
        simpa using this
      refine DFinsupp.ext fun j => ?_
      fin_cases j
      · exact Subtype.ext (by simp [hr0, hr0_z])
      · exact Subtype.ext (by simp [hr1, hr1_z])
      · exact Subtype.ext (by simp [hr2, hr2_z])
    · -- Surjectivity of DirectSum.coeAddMonoidHom
      rintro ⟨x, y, z⟩
      let u0 : V_sub 0 := ⟨(x, 0, 0), Submodule.mem_span_singleton.mpr ⟨x, by ext <;> simp [e]⟩⟩
      let u1 : V_sub 1 := ⟨(0, y, 0), Submodule.mem_span_singleton.mpr ⟨y, by ext <;> simp [e]⟩⟩
      let u2 : V_sub 2 := ⟨(0, 0, z), Submodule.mem_span_singleton.mpr ⟨z, by ext <;> simp [e]⟩⟩
      refine ⟨DirectSum.of _ 0 u0 + DirectSum.of _ 1 u1 + DirectSum.of _ 2 u2, ?_⟩
      ext <;> simp [u0, u1, u2]
  have h_ne : ∀ j : Fin 3, V_sub j ≠ ⊥ := by
    intro j h_bot
    have h_mem : e j ∈ V_sub j := Submodule.subset_span (Set.mem_singleton _)
    rw [h_bot] at h_mem
    fin_cases j
    · have : (1 : ℝ) = 0 := congrArg Prod.fst h_mem
      norm_num at this
    · have : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h_mem
      norm_num at this
    · have : (1 : ℝ) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h_mem
      norm_num at this
  exact ⟨V_sub, n, v, by norm_num, h_internal, hv_li, hv_span, h_ne⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.concat_bases_two_direct_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concat_bases_two_direct_sum

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.concat_bases_two_direct_sum_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concat_bases_two_direct_sum_witness

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.concat_bases_finite_direct_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concat_bases_finite_direct_sum

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter2.concat_bases_finite_direct_sum_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concat_bases_finite_direct_sum_witness

end

end QuantBible.LinearAnalysis1.Module2.Chapter2
