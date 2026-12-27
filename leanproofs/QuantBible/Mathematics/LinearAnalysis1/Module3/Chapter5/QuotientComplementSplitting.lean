-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 5 - Products and Quotients of Vector Spaces
# Target: Propositions 1, 2, and 3: Quotient-Complement Splitting and Basis Lifting
# Markdown Proof: [[Proof of Quotient-Complement Splitting and Basis Lifting]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3E
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, generalized
  from `F ∈ {ℝ, ℂ}` to an arbitrary field `F`. Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, and `[Module.Finite F (V ⧸ U)]` in
  Proposition 1 (plus `[Module.Finite F W]` in Proposition 1(a)).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes that when `U ⊔ W = ⊤`, the restricted quotient map `π|_W : W →ₗ[F] V ⧸ U`
is surjective.
-/
private lemma mkQ_restrict_surjective
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    (h_sup : U ⊔ W = ⊤) :
    Function.Surjective (U.mkQ.comp W.subtype) := by
  intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U q
  have h_mem : v ∈ U ⊔ W := by
    rw [h_sup]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp h_mem
  refine ⟨⟨w, hw⟩, ?_⟩
  change U.mkQ w = Submodule.Quotient.mk (u + w)
  rw [← Submodule.mkQ_apply, map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero U).mpr hu, zero_add]

/--
Establishes that when `IsCompl U W`, the restricted quotient map `π|_W : W →ₗ[F] V ⧸ U`
is bijective.
-/
private lemma mkQ_restrict_bijective
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    (h_compl : IsCompl U W) :
    Function.Bijective (U.mkQ.comp W.subtype) := by
  refine ⟨?_, mkQ_restrict_surjective U W h_compl.sup_eq_top⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  have h_zero : U.mkQ (w : V) = 0 := hw
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h_zero
  have h_inf : (w : V) ∈ U ⊓ W := ⟨h_zero, w.property⟩
  rw [h_compl.inf_eq_bot, Submodule.mem_bot] at h_inf
  exact Subtype.ext h_inf

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Proposition1

/--
Proposition 1(a): If `V ⧸ U` and `W` are finite-dimensional and `U ⊔ W = ⊤`,
then `finrank F (V ⧸ U) ≤ finrank F W`.
-/
theorem quotient_complement_dim_le
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    [Module.Finite F (V ⧸ U)]
    [Module.Finite F W]
    (h_sup : U ⊔ W = ⊤) :
    Module.finrank F (V ⧸ U) ≤ Module.finrank F W := by
  let πW : W →ₗ[F] (V ⧸ U) := U.mkQ.comp W.subtype
  have h_surj : Function.Surjective πW := mkQ_restrict_surjective U W h_sup
  have h_range : LinearMap.range πW = ⊤ := LinearMap.range_eq_top.mpr h_surj
  have h_equiv : (W ⧸ LinearMap.ker πW) ≃ₗ[F] (V ⧸ U) :=
    (πW.quotKerEquivRange).trans (LinearEquiv.ofTop _ h_range)
  have h_rn : Module.finrank F (W ⧸ LinearMap.ker πW) + Module.finrank F (LinearMap.ker πW) =
      Module.finrank F W := Submodule.finrank_quotient_add_finrank (LinearMap.ker πW)
  rw [h_equiv.finrank_eq] at h_rn
  omega

/--
Proposition 1(b): If `V ⧸ U` is finite-dimensional, then there exists a
finite-dimensional subspace `W` of `V` such that `IsCompl U W` and
`finrank F W = finrank F (V ⧸ U)`.
-/
theorem quotient_complement_exists
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    [Module.Finite F (V ⧸ U)] :
    ∃ W : Submodule F V,
      IsCompl U W ∧
      Module.Finite F W ∧
      Module.finrank F W = Module.finrank F (V ⧸ U) := by
  let b : Module.Basis (Fin (Module.finrank F (V ⧸ U))) F (V ⧸ U) :=
    Module.finBasis F (V ⧸ U)
  have h_lift : ∀ i, ∃ v : V, U.mkQ v = b i := by
    intro i
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective U (b i)
    exact ⟨v, hv⟩
  choose v hv using h_lift
  let W : Submodule F V := Submodule.span F (Set.range v)
  have h_sup : U ⊔ W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    let c : Fin (Module.finrank F (V ⧸ U)) →₀ F := b.repr (U.mkQ x)
    let w : V := Finsupp.linearCombination F v c
    have h_w_mem : w ∈ W := by
      exact (Finsupp.mem_span_range_iff_exists_finsupp).mpr ⟨c, rfl⟩
    have h_mkQ_w : U.mkQ w = U.mkQ x := by
      calc
        U.mkQ w = U.mkQ (c.sum fun i a => a • v i) := rfl
        _ = c.sum fun i a => a • U.mkQ (v i) := by
          simp [map_finsuppSum, map_smul]
        _ = c.sum fun i a => a • b i := by
          congr 1
          ext i
          rw [hv i]
        _ = ∑ i, c i • b i := by
          rw [Finsupp.sum_fintype]
          intro i
          exact zero_smul F (b i)
        _ = U.mkQ x := b.sum_repr (U.mkQ x)
    have h_u_mem : x - w ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h_mkQ_w, sub_self]
    have h_eq : (x - w) + w = x := sub_add_cancel x w
    rw [← h_eq]
    exact Submodule.add_mem_sup h_u_mem h_w_mem
  have h_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_sum_zero : ∑ i, c i • b i = 0 := by
      calc
        ∑ i, c i • b i = ∑ i, c i • U.mkQ (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv i]
        _ = U.mkQ (∑ i, c i • v i) := by
          simp [map_sum, map_smul]
        _ = U.mkQ 0 := by rw [hc]
        _ = 0 := map_zero _
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) c h_sum_zero
  have h_inf : U ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxU, hxW⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hxW
    have h_mkQ_x : U.mkQ x = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hxU
    have h_sum_zero : ∑ i, c i • b i = 0 := by
      calc
        ∑ i, c i • b i = ∑ i, c i • U.mkQ (v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hv i]
        _ = U.mkQ (∑ i, c i • v i) := by
          simp [map_sum, map_smul]
        _ = U.mkQ x := by
          rw [← hc, Finsupp.sum_fintype]
          intro i
          exact zero_smul F (v i)
        _ = 0 := h_mkQ_x
    have hc_zero : ∀ i, c i = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun i => c i) h_sum_zero
    calc
      x = Finsupp.linearCombination F v c := hc.symm
      _ = ∑ i, c i • v i := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        intro i
        exact zero_smul F (v i)
      _ = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hc_zero i, zero_smul]
  have h_compl : IsCompl U W := ⟨disjoint_iff.mpr h_inf, codisjoint_iff.mpr h_sup⟩
  have h_fin : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range v)
  have h_dim : Module.finrank F W = Module.finrank F (V ⧸ U) := by
    rw [finrank_span_eq_card h_li, Fintype.card_fin]
  exact ⟨W, h_compl, h_fin, h_dim⟩

/--
Proposition 1(c): If `V ⧸ U` is finite-dimensional, then `V` is linearly isomorphic
to `U × (V ⧸ U)`.
-/
theorem quotient_complement_prod_equiv
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    [Module.Finite F (V ⧸ U)] :
    Nonempty (V ≃ₗ[F] U × (V ⧸ U)) := by
  obtain ⟨W, h_compl, _, _⟩ := quotient_complement_exists U
  let eW : W ≃ₗ[F] (V ⧸ U) :=
    LinearEquiv.ofBijective (U.mkQ.comp W.subtype) (mkQ_restrict_bijective U W h_compl)
  let Φ : U × (V ⧸ U) →ₗ[F] V :=
    U.subtype.comp (LinearMap.fst F U (V ⧸ U)) +
      (W.subtype.comp eW.symm.toLinearMap).comp (LinearMap.snd F U (V ⧸ U))
  have h_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have h_sum : (p.1 : V) + (eW.symm p.2 : V) = 0 := hp
    have h_u_eq : (p.1 : V) = -(eW.symm p.2 : V) := eq_neg_of_add_eq_zero_left h_sum
    have h_u_in_inf : (p.1 : V) ∈ U ⊓ W := by
      refine ⟨p.1.property, ?_⟩
      rw [h_u_eq]
      exact Submodule.neg_mem W (eW.symm p.2).property
    rw [h_compl.inf_eq_bot, Submodule.mem_bot] at h_u_in_inf
    have h_p1 : p.1 = 0 := Subtype.ext h_u_in_inf
    have h_w_zero : (eW.symm p.2 : V) = 0 := by
      rw [h_u_in_inf, zero_add] at h_sum
      exact h_sum
    have h_p2 : p.2 = 0 := by
      have h_symm_zero : eW.symm p.2 = 0 := Subtype.ext h_w_zero
      calc
        p.2 = eW (eW.symm p.2) := (eW.apply_symm_apply p.2).symm
        _ = eW 0 := by rw [h_symm_zero]
        _ = 0 := map_zero eW
    exact Prod.ext h_p1 h_p2
  have h_surj : Function.Surjective Φ := by
    intro v
    have h_mem : v ∈ U ⊔ W := by
      rw [h_compl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp h_mem
    refine ⟨(⟨u, hu⟩, eW ⟨w, hw⟩), ?_⟩
    change u + (eW.symm (eW ⟨w, hw⟩) : V) = u + w
    rw [eW.symm_apply_apply]
  exact ⟨(LinearEquiv.ofBijective Φ ⟨h_inj, h_surj⟩).symm⟩

end Proposition1

section Proposition2

/--
Proposition 2: If `IsCompl U W` and `w : Fin m → W` is linearly independent and spans `W`,
then the projected family `i ↦ U.mkQ (w i)` is linearly independent and spans `V ⧸ U`.
-/
theorem quotient_basis_projection
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    (h_compl : IsCompl U W)
    {m : ℕ}
    (w : Fin m → W)
    (h_li : LinearIndependent F w)
    (h_span : Submodule.span F (Set.range w) = ⊤) :
    LinearIndependent F (fun i => U.mkQ (w i)) ∧
    Submodule.span F (Set.range (fun i => U.mkQ (w i))) = ⊤ := by
  let eW : W ≃ₗ[F] (V ⧸ U) :=
    LinearEquiv.ofBijective (U.mkQ.comp W.subtype) (mkQ_restrict_bijective U W h_compl)
  constructor
  · exact h_li.map' eW.toLinearMap eW.ker
  · rw [Submodule.eq_top_iff']
    intro q
    let x : W := eW.symm q
    have h_x_mem : x ∈ Submodule.span F (Set.range w) := by
      rw [h_span]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h_x_mem
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, ?_⟩
    calc
      Finsupp.linearCombination F (fun i => U.mkQ (w i)) c
          = eW (Finsupp.linearCombination F w c) := by
            simp [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, eW]
      _ = eW x := by rw [Finsupp.linearCombination_apply, hc]
      _ = q := eW.apply_symm_apply q

end Proposition2

section Proposition3

/--
Proposition 3: If `v : Fin m → V` projects to a linearly independent spanning family
of `V ⧸ U` and `u : Fin n → U` is linearly independent and spans `U`, then the combined
family `Sum.elim v (fun k => (u k : V)) : Fin m ⊕ Fin n → V` is linearly independent
and spans `V`.
-/
theorem quotient_basis_lifting
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V)
    {m n : ℕ}
    (v : Fin m → V)
    (h_v_li : LinearIndependent F (fun j => U.mkQ (v j)))
    (h_v_span : Submodule.span F (Set.range (fun j => U.mkQ (v j))) = ⊤)
    (u : Fin n → U)
    (h_u_li : LinearIndependent F u)
    (h_u_span : Submodule.span F (Set.range u) = ⊤) :
    LinearIndependent F (Sum.elim v (fun k => (u k : V))) ∧
    Submodule.span F (Set.range (Sum.elim v (fun k => (u k : V)))) = ⊤ := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h_split : (∑ j : Fin m, c (Sum.inl j) • v j) +
        (∑ k : Fin n, c (Sum.inr k) • (u k : V)) = 0 := by
      simpa [Fintype.sum_sum_type] using hc
    have h_mkQ_sum : ∑ j : Fin m, c (Sum.inl j) • U.mkQ (v j) = 0 := by
      have h_apply := congrArg U.mkQ h_split
      rw [map_add, map_zero, map_sum, map_sum] at h_apply
      have h_u_zero : ∑ k : Fin n, U.mkQ (c (Sum.inr k) • (u k : V)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (u k).property,
          smul_zero]
      rw [h_u_zero, add_zero] at h_apply
      simpa [map_smul] using h_apply
    have h_a_zero : ∀ j : Fin m, c (Sum.inl j) = 0 :=
      (Fintype.linearIndependent_iff.mp h_v_li) (fun j => c (Sum.inl j)) h_mkQ_sum
    have h_u_sum_V : ∑ k : Fin n, c (Sum.inr k) • (u k : V) = 0 := by
      have h_v_zero : ∑ j : Fin m, c (Sum.inl j) • v j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [h_a_zero j, zero_smul]
      rw [h_v_zero, zero_add] at h_split
      exact h_split
    have h_u_sum : ∑ k : Fin n, c (Sum.inr k) • u k = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h_u_sum_V
    have h_b_zero : ∀ k : Fin n, c (Sum.inr k) = 0 :=
      (Fintype.linearIndependent_iff.mp h_u_li) (fun k => c (Sum.inr k)) h_u_sum
    intro x
    cases x with
    | inl j => exact h_a_zero j
    | inr k => exact h_b_zero k
  · rw [Submodule.eq_top_iff']
    intro x
    have h_q_mem : U.mkQ x ∈ Submodule.span F (Set.range (fun j => U.mkQ (v j))) := by
      rw [h_v_span]
      exact Submodule.mem_top
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h_q_mem
    let xv : V := Finsupp.linearCombination F v a
    have h_mkQ_xv : U.mkQ xv = U.mkQ x := by
      calc
        U.mkQ xv = Finsupp.linearCombination F (fun j => U.mkQ (v j)) a := by
          simp [xv, Finsupp.linearCombination_apply, map_finsuppSum, map_smul]
        _ = U.mkQ x := ha
    have h_diff_in_U : x - xv ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h_mkQ_xv, sub_self]
    let xu : U := ⟨x - xv, h_diff_in_U⟩
    have h_xu_mem : xu ∈ Submodule.span F (Set.range u) := by
      rw [h_u_span]
      exact Submodule.mem_top
    obtain ⟨b, hb⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h_xu_mem
    have h_xv_in : xv ∈ Submodule.span F (Set.range (Sum.elim v (fun k => (u k : V)))) := by
      refine Submodule.span_mono ?_ ((Finsupp.mem_span_range_iff_exists_finsupp).mpr ⟨a, rfl⟩)
      rintro _ ⟨j, rfl⟩
      exact ⟨Sum.inl j, rfl⟩
    have h_xu_in : (xu : V) ∈ Submodule.span F (Set.range (Sum.elim v (fun k => (u k : V)))) := by
      have h_coe : (xu : V) = Finsupp.linearCombination F (fun k => (u k : V)) b := by
        have h_eq := congrArg U.subtype hb
        simpa [Finsupp.linearCombination_apply, map_finsuppSum, map_smul] using h_eq.symm
      rw [h_coe]
      refine Submodule.span_mono ?_ ((Finsupp.mem_span_range_iff_exists_finsupp).mpr ⟨b, rfl⟩)
      rintro _ ⟨k, rfl⟩
      exact ⟨Sum.inr k, rfl⟩
    have h_decomp : xv + (xu : V) = x := by
      change xv + (x - xv) = x
      exact add_sub_cancel xv x
    rw [← h_decomp]
    exact Submodule.add_mem _ h_xv_in h_xu_in

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of Propositions 1, 2, and 3 are jointly satisfiable on
`V = Fin 3 → ℝ` with proper nonzero subspaces `U = span {e₀}` and `W = span {e₁, e₂}`
satisfying `IsCompl U W` and `finrank ℝ W = 2 = finrank ℝ ((Fin 3 → ℝ) ⧸ U)`.
-/
lemma quotient_complement_splitting_witness :
    ∃ (U W : Submodule ℝ (Fin 3 → ℝ)),
      Nontrivial (Fin 3 → ℝ) ∧
      U ≠ ⊥ ∧
      W ≠ ⊥ ∧
      IsCompl U W ∧
      Module.Finite ℝ W ∧
      Module.finrank ℝ W = Module.finrank ℝ ((Fin 3 → ℝ) ⧸ U) := by
  let U : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 1 = 0 ∧ x 2 = 0}
      add_mem' := fun {a b} ha hb => by
        exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c {a} ha => by
        exact ⟨by simp [ha.1], by simp [ha.2]⟩ }
  let W : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 0 = 0}
      add_mem' := fun {a b} ha hb => by
        change (a + b) 0 = 0
        rw [Pi.add_apply, ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by
        change (c • a) 0 = 0
        rw [Pi.smul_apply, smul_eq_mul, ha, mul_zero] }
  have h_U_ne : U ≠ ⊥ := by
    intro h_bot
    have h_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ U := ⟨rfl, rfl⟩
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h0 := congrFun h_mem 0
    norm_num at h0
  have h_W_ne : W ≠ ⊥ := by
    intro h_bot
    have h_mem : (![0, 1, 0] : Fin 3 → ℝ) ∈ W := rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h1 := congrFun h_mem 1
    norm_num at h1
  have h_inf : U ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    ext i
    fin_cases i
    · exact hx.2
    · exact hx.1.1
    · exact hx.1.2
  have h_sup : U ⊔ W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    let u : Fin 3 → ℝ := ![x 0, 0, 0]
    let w : Fin 3 → ℝ := ![0, x 1, x 2]
    have hu : u ∈ U := ⟨rfl, rfl⟩
    have hw : w ∈ W := rfl
    have h_eq : u + w = x := by
      ext i
      fin_cases i <;> simp [u, w]
    rw [← h_eq]
    exact Submodule.add_mem_sup hu hw
  have h_compl : IsCompl U W := ⟨disjoint_iff.mpr h_inf, codisjoint_iff.mpr h_sup⟩
  have h_fin : Module.Finite ℝ W := inferInstance
  have h_dim : Module.finrank ℝ W = Module.finrank ℝ ((Fin 3 → ℝ) ⧸ U) := by
    let eW : W ≃ₗ[ℝ] ((Fin 3 → ℝ) ⧸ U) :=
      LinearEquiv.ofBijective (U.mkQ.comp W.subtype) (mkQ_restrict_bijective U W h_compl)
    exact eW.finrank_eq
  exact ⟨U, W, inferInstance, h_U_ne, h_W_ne, h_compl, h_fin, h_dim⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_complement_dim_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_complement_dim_le

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_complement_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_complement_exists

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_complement_prod_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_complement_prod_equiv

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_basis_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_basis_projection

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_basis_lifting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_basis_lifting

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.quotient_complement_splitting_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_complement_splitting_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
