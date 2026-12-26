-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces / Chapter 3
# Target: Theorem: Hyperplane-Intersection Representation of Proper Subspaces
# Markdown Proof: [[Proof of Hyperplane-Intersection Representation of Proper Subspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 2C
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]` represents `𝔽 ∈ {ℝ, ℂ}`,
  and `[Module.Finite 𝔽 V]` expresses that `V` is finite-dimensional over `𝔽`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a vector lies in the span of all basis vectors except `b i₀`
if and only if its `i₀`-th coordinate in the basis `b` vanishes.
-/
private lemma mem_span_basis_erase_iff
    {𝔽 V ι : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [Finite ι]
    (b : Module.Basis ι 𝔽 V)
    (i₀ : ι)
    (v : V) :
    v ∈ Submodule.span 𝔽 (b '' {i : ι | i ≠ i₀}) ↔ b.repr v i₀ = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hv
    have h_sub : Submodule.span 𝔽 (b '' {i : ι | i ≠ i₀}) ≤ LinearMap.ker (b.coord i₀) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hi.symm]
    have h_ker : v ∈ LinearMap.ker (b.coord i₀) := h_sub hv
    simpa [LinearMap.mem_ker, Module.Basis.coord_apply] using h_ker
  · intro h_zero
    have h_sum : v = ∑ i : ι, b.repr v i • b i := (b.sum_repr v).symm
    rw [h_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hi : i = i₀
    · subst hi
      simp [h_zero]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Every proper subspace `U` of a finite-dimensional vector space `V` of
dimension `n ≥ 1` over `𝔽 ∈ {ℝ, ℂ}` equals the intersection of `n - dim U`
hyperplanes (subspaces of dimension `n - 1`).
-/
theorem hyperplane_intersection_rep
    {𝔽 V : Type*}
    [RCLike 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [Module.Finite 𝔽 V]
    (h_dim_pos : 1 ≤ Module.finrank 𝔽 V)
    (U : Submodule 𝔽 V)
    (h_proper : U ≠ ⊤) :
    ∃ H : Fin (Module.finrank 𝔽 V - Module.finrank 𝔽 U) → Submodule 𝔽 V,
      (∀ k, Module.finrank 𝔽 (H k) = Module.finrank 𝔽 V - 1) ∧
      U = ⨅ k, H k := by
  classical
  set m : ℕ := Module.finrank 𝔽 U
  set n : ℕ := Module.finrank 𝔽 V
  set r : ℕ := n - m
  -- Milestone 1: Construct a complementary subspace `W` of `U` and compute `finrank 𝔽 W`.
  obtain ⟨W, h_compl⟩ := Submodule.exists_isCompl U
  have h_add : Module.finrank 𝔽 U + Module.finrank 𝔽 W = Module.finrank 𝔽 V := by
    have h_eq : Module.finrank 𝔽 (U × W) = Module.finrank 𝔽 V :=
      (Submodule.prodEquivOfIsCompl U W h_compl).finrank_eq
    rwa [Module.finrank_prod] at h_eq
  have h_W_ne_bot : W ≠ ⊥ := by
    intro h_bot
    apply h_proper
    have h_sup : U ⊔ W = ⊤ := h_compl.sup_eq_top
    rwa [h_bot, sup_bot_eq] at h_sup
  have h_W_pos : 1 ≤ Module.finrank 𝔽 W := by
    by_contra h_not
    have h_zero : Module.finrank 𝔽 W = 0 := by omega
    have h_bot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h_sub : Subsingleton W := Module.finrank_zero_iff.mp h_zero
      exact congrArg Subtype.val (Subsingleton.elim ⟨w, hw⟩ 0)
    exact h_W_ne_bot h_bot
  have h_m_lt_n : m < n := by omega
  have h_m_add_r : m + r = n := by omega
  have h_r_pos : 1 ≤ r := by omega
  have _ : 1 ≤ n := h_dim_pos
  have h_finrank_W : Module.finrank 𝔽 W = r := by omega
  -- Milestone 3: Form bases `bU` of `U`, `bW` of `W`, and combine them into a basis `b` of `V`.
  let bU : Module.Basis (Fin m) 𝔽 U := Module.finBasis 𝔽 U
  let bW : Module.Basis (Fin r) 𝔽 W :=
    (Module.finBasis 𝔽 W).reindex (finCongr h_finrank_W)
  let b : Module.Basis (Fin m ⊕ Fin r) 𝔽 V :=
    (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W h_compl)
  -- Milestone 4: Define `H k` as the span of all basis vectors except `b (Sum.inr k)`.
  let H : Fin r → Submodule 𝔽 V := fun k =>
    Submodule.span 𝔽 (b '' {x : Fin m ⊕ Fin r | x ≠ Sum.inr k})
  refine ⟨H, ?_, ?_⟩
  -- Milestone 5: Verify each `H k` has dimension `n - 1`.
  · intro k
    have h_li :
        LinearIndependent 𝔽 (fun x : {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} => b x.val) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have h_range :
        Set.range (fun x : {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} => b x.val) =
          b '' {x : Fin m ⊕ Fin r | x ≠ Sum.inr k} := by
      ext v
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have h_card : Fintype.card {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} = n - 1 := by
      have h1 : Fintype.card {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} =
          Fintype.card (Fin m ⊕ Fin r) - 1 :=
        Fintype.card_subtype_compl (fun x : Fin m ⊕ Fin r => x = Sum.inr k)
          |>.trans (by simp)
      simp [Fintype.card_sum, h_m_add_r, h1]
    calc
      Module.finrank 𝔽 (H k)
          = Module.finrank 𝔽
              (Submodule.span 𝔽
                (Set.range (fun x : {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} => b x.val))) := by
              rw [h_range]
      _ = Fintype.card {x : Fin m ⊕ Fin r // x ≠ Sum.inr k} :=
            finrank_span_eq_card h_li
      _ = n - 1 := h_card
  -- Milestone 6: Verify `U = ⨅ k, H k` via unique basis representation.
  · ext v
    rw [Submodule.mem_iInf]
    simp_rw [H, mem_span_basis_erase_iff b]
    have h_v : v = ∑ i : Fin m, b.repr v (Sum.inl i) • b (Sum.inl i) +
        ∑ j : Fin r, b.repr v (Sum.inr j) • b (Sum.inr j) := by
      calc
        v = ∑ x : Fin m ⊕ Fin r, b.repr v x • b x := (b.sum_repr v).symm
        _ = ∑ i : Fin m, b.repr v (Sum.inl i) • b (Sum.inl i) +
            ∑ j : Fin r, b.repr v (Sum.inr j) • b (Sum.inr j) := by
              rw [Fintype.sum_sum_type]
    have h_inl_mem : ∀ i : Fin m, b (Sum.inl i) ∈ U := by
      intro i
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply, Submodule.prodEquivOfIsCompl]
      change (U.subtype.coprod W.subtype) (bU i, 0) ∈ U
      simp [(bU i).property]
    have h_inr_mem : ∀ j : Fin r, b (Sum.inr j) ∈ W := by
      intro j
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
        Function.comp_apply, LinearMap.inr_apply, Submodule.prodEquivOfIsCompl]
      change (U.subtype.coprod W.subtype) (0, bW j) ∈ W
      simp [(bW j).property]
    constructor
    · intro hv k
      set uPart : V := ∑ i : Fin m, b.repr v (Sum.inl i) • b (Sum.inl i)
      set wPart : V := ∑ j : Fin r, b.repr v (Sum.inr j) • b (Sum.inr j)
      have hu_mem : uPart ∈ U :=
        Submodule.sum_mem U (fun i _ => Submodule.smul_mem U _ (h_inl_mem i))
      have hw_mem_W : wPart ∈ W :=
        Submodule.sum_mem W (fun j _ => Submodule.smul_mem W _ (h_inr_mem j))
      have hw_eq : wPart = v - uPart := by
        have : v = uPart + wPart := h_v
        exact eq_sub_of_add_eq' this.symm
      have hw_mem_U : wPart ∈ U := by
        rw [hw_eq]
        exact U.sub_mem hv hu_mem
      have hw_zero : wPart = 0 := by
        have : wPart ∈ U ⊓ W := ⟨hw_mem_U, hw_mem_W⟩
        rwa [h_compl.inf_eq_bot, Submodule.mem_bot] at this
      have h_repr_w : b.repr wPart (Sum.inr k) = 0 := by
        simp [hw_zero]
      have h_eval : b.repr wPart (Sum.inr k) = b.repr v (Sum.inr k) := by
        simp [wPart, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply]
      rwa [h_eval] at h_repr_w
    · intro h_zero
      have h_w_zero : ∑ j : Fin r, b.repr v (Sum.inr j) • b (Sum.inr j) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j _
        simp [h_zero j]
      rw [h_v, h_w_zero, add_zero]
      exact Submodule.sum_mem U (fun i _ => Submodule.smul_mem U _ (h_inl_mem i))

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `hyperplane_intersection_rep` are jointly
satisfiable by the one-dimensional line `span {e₀}` in `ℝ³`.
-/
lemma hyperplane_intersection_rep_witness :
    ∃ (U : Submodule ℝ (Fin 3 → ℝ)),
      1 ≤ Module.finrank ℝ (Fin 3 → ℝ) ∧
      U ≠ ⊤ ∧
      U ≠ ⊥ ∧
      1 ≤ Module.finrank ℝ (Fin 3 → ℝ) - Module.finrank ℝ U := by
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  let U : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₀}
  have h_e₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [e₀] at this
  have h_fin_U : Module.finrank ℝ U = 1 := by
    have h_li : LinearIndependent ℝ (fun _ : Unit => e₀) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg _
      simp only [Fintype.sum_unique, smul_eq_zero] at hg
      exact hg.resolve_right h_e₀_ne
    have h_eq : U = Submodule.span ℝ (Set.range (fun _ : Unit => e₀)) := by
      simp [U]
    rw [h_eq]
    simpa using finrank_span_eq_card h_li
  have h_fin_V : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    simp
  refine ⟨U, by omega, ?_, ?_, by omega⟩
  · intro h_top
    have : Module.finrank ℝ U = Module.finrank ℝ (Fin 3 → ℝ) := by
      rw [h_top, finrank_top]
    omega
  · intro h_bot
    have h_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    rw [h_bot, Submodule.mem_bot] at h_mem
    exact h_e₀_ne h_mem

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.hyperplane_intersection_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hyperplane_intersection_rep

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.hyperplane_intersection_rep_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hyperplane_intersection_rep_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3
