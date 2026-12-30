-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 4: Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: Equivalent Characterizations of Unitary Operators
# Markdown Proof: [[Proof of Equivalent Characterizations of Unitary Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.53
  (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`) and a finite-dimensional
  inner product space `V` indexed by a finite orthonormal basis `b : OrthonormalBasis ι 𝕜 V`.
  Additional Lean-only technical typeclasses: `[Fintype ι]`, `[DecidableEq ι]`,
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open LinearMap

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a linear operator on a finite-dimensional inner product space satisfies
`S^* S = id` if and only if it preserves norms.
-/
private lemma adjoint_comp_self_eq_id_iff_norm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V) :
    adjoint S ∘ₗ S = LinearMap.id ↔ ∀ v : V, ‖S v‖ = ‖v‖ := by
  constructor
  · intro h_eq v
    have h_inner : inner 𝕜 (S v) (S v) = inner 𝕜 v v := by
      calc
        inner 𝕜 (S v) (S v)
            = inner 𝕜 ((adjoint S ∘ₗ S) v) v := by
              rw [comp_apply, adjoint_inner_left]
        _ = inner 𝕜 v v := by
              rw [h_eq, id_apply]
    have h_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : RCLike.re (inner 𝕜 (S v) (S v)) = ‖S v‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K]
      have h2 : RCLike.re (inner 𝕜 v v) = ‖v‖ ^ 2 := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [← h1, ← h2, h_inner]
    nlinarith [norm_nonneg (S v), norm_nonneg v]
  · intro h_norm
    apply LinearMap.ext
    intro v
    apply ext_inner_right 𝕜
    intro w
    calc
      inner 𝕜 ((adjoint S ∘ₗ S) v) w
          = inner 𝕜 (S v) (S w) := by
            rw [comp_apply, adjoint_inner_left]
      _ = inner 𝕜 v w := by
            have h_iso : Isometry S := by
              refine AddMonoidHomClass.isometry_of_norm S h_norm
            exact (LinearIsometry.inner_map_map
              { toLinearMap := S, norm_map' := h_norm } v w)
      _ = inner 𝕜 (LinearMap.id v) w := by
            rw [id_apply]

/--
Shows that every norm-preserving linear operator on a finite-dimensional space is bijective.
-/
private lemma bijective_of_norm_preserving
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V)
    (h_norm : ∀ v : V, ‖S v‖ = ‖v‖) :
    Function.Bijective S := by
  have h_inj : Function.Injective S := by
    intro u v h_eq
    have h_sub : ‖S (u - v)‖ = 0 := by
      rw [map_sub, h_eq, sub_self, norm_zero]
    rw [h_norm] at h_sub
    exact sub_eq_zero.mp (norm_eq_zero.mp h_sub)
  exact ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the equivalence of the six standard characterizations of unitary operators on a
finite-dimensional inner product space `V` over `ℝ` or `ℂ` with an orthonormal basis `b`:
(a) `S` is an invertible isometry;
(b) `S^* S = S S^* = I_V`;
(c) `S` is invertible with `S⁻¹ = S^*`;
(d) `(S (b i))` is an orthonormal basis of `V`;
(e) the rows of the matrix of `S` with respect to `b` form an orthonormal basis of
    `EuclideanSpace 𝕜 ι`;
(f) `S^*` is an invertible isometry.
-/
theorem equivalent_characterizations_of_unitary_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 V)
    (S : V →ₗ[𝕜] V) :
    let condA := Function.Bijective S ∧ ∀ v : V, ‖S v‖ = ‖v‖
    let condB := adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ adjoint S = LinearMap.id
    let condC := ∃ (e : V ≃ₗ[𝕜] V), e.toLinearMap = S ∧ e.symm.toLinearMap = adjoint S
    let condD := Orthonormal 𝕜 (fun i => S (b i)) ∧
      Submodule.span 𝕜 (Set.range (fun i => S (b i))) = ⊤
    let condE :=
      let rows : ι → EuclideanSpace 𝕜 ι :=
        fun j => WithLp.toLp 2 (fun k => inner 𝕜 (b j) (S (b k)))
      Orthonormal 𝕜 rows ∧ Submodule.span 𝕜 (Set.range rows) = ⊤
    let condF := Function.Bijective (adjoint S) ∧ ∀ v : V, ‖adjoint S v‖ = ‖v‖
    (condA → condB) ∧ (condB → condC) ∧ (condC → condD) ∧
    (condD → condE) ∧ (condE → condF) ∧ (condF → condA) := by
  classical
  have h_ab : (Function.Bijective S ∧ ∀ v : V, ‖S v‖ = ‖v‖) →
      (adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ adjoint S = LinearMap.id) := by
    intro ⟨h_bij, h_norm⟩
    have h_left : adjoint S ∘ₗ S = LinearMap.id :=
      (adjoint_comp_self_eq_id_iff_norm S).mpr h_norm
    refine ⟨h_left, ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := h_bij.2 w
    calc
      (S ∘ₗ adjoint S) (S v)
          = S ((adjoint S ∘ₗ S) v) := rfl
      _ = S v := by rw [h_left, id_apply]
      _ = LinearMap.id (S v) := rfl
  have h_bc : (adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ adjoint S = LinearMap.id) →
      (∃ (e : V ≃ₗ[𝕜] V), e.toLinearMap = S ∧ e.symm.toLinearMap = adjoint S) := by
    intro ⟨h_left, h_right⟩
    refine ⟨LinearEquiv.ofLinearMap S (adjoint S) h_right h_left, rfl, rfl⟩
  have h_cd : (∃ (e : V ≃ₗ[𝕜] V), e.toLinearMap = S ∧ e.symm.toLinearMap = adjoint S) →
      (Orthonormal 𝕜 (fun i => S (b i)) ∧
        Submodule.span 𝕜 (Set.range (fun i => S (b i))) = ⊤) := by
    intro ⟨e, he, he_symm⟩
    have h_left : adjoint S ∘ₗ S = LinearMap.id := by
      rw [← he_symm, ← he]
      exact LinearMap.ext e.symm_apply_apply
    have h_norm : ∀ v : V, ‖S v‖ = ‖v‖ :=
      (adjoint_comp_self_eq_id_iff_norm S).mp h_left
    have h_orth : Orthonormal 𝕜 (fun i => S (b i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      calc
        inner 𝕜 (S (b i)) (S (b j))
            = inner 𝕜 ((adjoint S ∘ₗ S) (b i)) (b j) := by
              rw [comp_apply, adjoint_inner_left]
        _ = inner 𝕜 (b i) (b j) := by rw [h_left, id_apply]
        _ = if i = j then (1 : 𝕜) else 0 := orthonormal_iff_ite.mp b.orthonormal i j
    have h_span : Submodule.span 𝕜 (Set.range (fun i => S (b i))) = ⊤ := by
      have h_lin : LinearIndependent 𝕜 (fun i => S (b i)) := h_orth.linearIndependent
      have h_card : Fintype.card ι = Module.finrank 𝕜 V :=
        (Module.finrank_eq_card_basis b.toBasis).symm
      by_cases h_ne : Nonempty ι
      · exact h_lin.span_eq_top_of_card_eq_finrank h_card
      · have h_empty : IsEmpty ι := not_nonempty_iff.mp h_ne
        have h_fin0 : Module.finrank 𝕜 V = 0 := by
          rw [← h_card, Fintype.card_eq_zero]
        have : Subsingleton V := Module.finrank_zero_iff.mp h_fin0
        ext x
        simp [Subsingleton.elim x 0]
    exact ⟨h_orth, h_span⟩
  have h_de : (Orthonormal 𝕜 (fun i => S (b i)) ∧
        Submodule.span 𝕜 (Set.range (fun i => S (b i))) = ⊤) →
      (let rows : ι → EuclideanSpace 𝕜 ι :=
        fun j => WithLp.toLp 2 (fun k => inner 𝕜 (b j) (S (b k)))
      Orthonormal 𝕜 rows ∧ Submodule.span 𝕜 (Set.range rows) = ⊤) := by
    intro ⟨h_orth_img, _⟩
    have h_norm : ∀ v : V, ‖S v‖ = ‖v‖ := by
      intro v
      have h_inner_eq : inner 𝕜 (S v) (S v) = inner 𝕜 v v := by
        have h_sum_v : v = ∑ i : ι, inner 𝕜 (b i) v • b i := (b.sum_repr' v).symm
        conv_lhs => rw [h_sum_v]
        conv_rhs => rw [h_sum_v]
        simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [orthonormal_iff_ite.mp h_orth_img j i, orthonormal_iff_ite.mp b.orthonormal j i]
      have h_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 : RCLike.re (inner 𝕜 (S v) (S v)) = ‖S v‖ ^ 2 := by
          simp [inner_self_eq_norm_sq_to_K]
        have h2 : RCLike.re (inner 𝕜 v v) = ‖v‖ ^ 2 := by
          simp [inner_self_eq_norm_sq_to_K]
        rw [← h1, ← h2, h_inner_eq]
      nlinarith [norm_nonneg (S v), norm_nonneg v]
    have h_bij : Function.Bijective S := bijective_of_norm_preserving S h_norm
    have h_right : S ∘ₗ adjoint S = LinearMap.id := (h_ab ⟨h_bij, h_norm⟩).2
    let rows : ι → EuclideanSpace 𝕜 ι :=
      fun j => WithLp.toLp 2 (fun k => inner 𝕜 (b j) (S (b k)))
    have h_rows_orth : Orthonormal 𝕜 rows := by
      rw [orthonormal_iff_ite]
      intro j m
      have h_row_inner : inner 𝕜 (rows j) (rows m) =
          inner 𝕜 (adjoint S (b m)) (adjoint S (b j)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, rows, Pi.star_apply]
        calc
          ∑ k : ι, inner 𝕜 (b m) (S (b k)) * star (inner 𝕜 (b j) (S (b k)))
              = ∑ k : ι, inner 𝕜 (b m) (S (b k)) * inner 𝕜 (S (b k)) (b j) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [RCLike.star_def, inner_conj_symm]
          _ = ∑ k : ι, inner 𝕜 (adjoint S (b m)) (b k) * inner 𝕜 (b k) (adjoint S (b j)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [adjoint_inner_right, adjoint_inner_left]
          _ = inner 𝕜 (adjoint S (b m)) (adjoint S (b j)) := by
                exact b.sum_inner_mul_inner (adjoint S (b m)) (adjoint S (b j))
      calc
        inner 𝕜 (rows j) (rows m)
            = inner 𝕜 (adjoint S (b m)) (adjoint S (b j)) := h_row_inner
        _ = inner 𝕜 ((S ∘ₗ adjoint S) (b m)) (b j) := by
              rw [comp_apply, adjoint_inner_right]
        _ = inner 𝕜 (b m) (b j) := by rw [h_right, id_apply]
        _ = if m = j then (1 : 𝕜) else 0 := orthonormal_iff_ite.mp b.orthonormal m j
        _ = if j = m then (1 : 𝕜) else 0 := by simp [eq_comm]
    have h_rows_span : Submodule.span 𝕜 (Set.range rows) = ⊤ := by
      have h_lin : LinearIndependent 𝕜 rows := h_rows_orth.linearIndependent
      have h_card : Fintype.card ι = Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) :=
        finrank_euclideanSpace.symm
      by_cases h_ne : Nonempty ι
      · exact h_lin.span_eq_top_of_card_eq_finrank h_card
      · have h_empty : IsEmpty ι := not_nonempty_iff.mp h_ne
        have h_fin0 : Module.finrank 𝕜 (EuclideanSpace 𝕜 ι) = 0 := by
          rw [← h_card, Fintype.card_eq_zero]
        have : Subsingleton (EuclideanSpace 𝕜 ι) := Module.finrank_zero_iff.mp h_fin0
        ext x
        simp [Subsingleton.elim x 0]
    exact ⟨h_rows_orth, h_rows_span⟩
  have h_ef : (let rows : ι → EuclideanSpace 𝕜 ι :=
        fun j => WithLp.toLp 2 (fun k => inner 𝕜 (b j) (S (b k)))
      Orthonormal 𝕜 rows ∧ Submodule.span 𝕜 (Set.range rows) = ⊤) →
      (Function.Bijective (adjoint S) ∧ ∀ v : V, ‖adjoint S v‖ = ‖v‖) := by
    intro ⟨h_rows_orth, _⟩
    let rows : ι → EuclideanSpace 𝕜 ι :=
      fun j => WithLp.toLp 2 (fun k => inner 𝕜 (b j) (S (b k)))
    have h_adj_orth : Orthonormal 𝕜 (fun j => adjoint S (b j)) := by
      rw [orthonormal_iff_ite]
      intro j m
      have h_inner_eq : inner 𝕜 (adjoint S (b j)) (adjoint S (b m)) =
          inner 𝕜 (rows m) (rows j) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, rows, Pi.star_apply]
        calc
          inner 𝕜 (adjoint S (b j)) (adjoint S (b m))
              = ∑ k : ι, inner 𝕜 (adjoint S (b j)) (b k) * inner 𝕜 (b k) (adjoint S (b m)) := by
                exact (b.sum_inner_mul_inner (adjoint S (b j)) (adjoint S (b m))).symm
          _ = ∑ k : ι, inner 𝕜 (b j) (S (b k)) * inner 𝕜 (S (b k)) (b m) := by
                congr 1; ext k
                rw [adjoint_inner_left, adjoint_inner_right]
          _ = ∑ k : ι, inner 𝕜 (b j) (S (b k)) * star (inner 𝕜 (b m) (S (b k))) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [RCLike.star_def, inner_conj_symm]
      calc
        inner 𝕜 (adjoint S (b j)) (adjoint S (b m))
            = inner 𝕜 (rows m) (rows j) := h_inner_eq
        _ = if m = j then (1 : 𝕜) else 0 := orthonormal_iff_ite.mp h_rows_orth m j
        _ = if j = m then (1 : 𝕜) else 0 := by simp [eq_comm]
    have h_norm : ∀ v : V, ‖adjoint S v‖ = ‖v‖ := by
      intro v
      have h_inner_eq : inner 𝕜 (adjoint S v) (adjoint S v) = inner 𝕜 v v := by
        have h_sum_v : v = ∑ i : ι, inner 𝕜 (b i) v • b i := (b.sum_repr' v).symm
        conv_lhs => rw [h_sum_v]
        conv_rhs => rw [h_sum_v]
        simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [orthonormal_iff_ite.mp h_adj_orth j i, orthonormal_iff_ite.mp b.orthonormal j i]
      have h_sq : ‖adjoint S v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 : RCLike.re (inner 𝕜 (adjoint S v) (adjoint S v)) = ‖adjoint S v‖ ^ 2 := by
          simp [inner_self_eq_norm_sq_to_K]
        have h2 : RCLike.re (inner 𝕜 v v) = ‖v‖ ^ 2 := by
          simp [inner_self_eq_norm_sq_to_K]
        rw [← h1, ← h2, h_inner_eq]
      nlinarith [norm_nonneg (adjoint S v), norm_nonneg v]
    exact ⟨bijective_of_norm_preserving (adjoint S) h_norm, h_norm⟩
  have h_fa : (Function.Bijective (adjoint S) ∧ ∀ v : V, ‖adjoint S v‖ = ‖v‖) →
      (Function.Bijective S ∧ ∀ v : V, ‖S v‖ = ‖v‖) := by
    intro ⟨h_bij_adj, h_norm_adj⟩
    have h_right : S ∘ₗ adjoint S = LinearMap.id := by
      have h_star : adjoint (adjoint S) ∘ₗ adjoint S = LinearMap.id :=
        (adjoint_comp_self_eq_id_iff_norm (adjoint S)).mpr h_norm_adj
      rwa [adjoint_adjoint] at h_star
    have h_left : adjoint S ∘ₗ S = LinearMap.id := by
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := h_bij_adj.2 v
      calc
        (adjoint S ∘ₗ S) (adjoint S w)
            = adjoint S ((S ∘ₗ adjoint S) w) := rfl
        _ = adjoint S w := by rw [h_right, id_apply]
        _ = LinearMap.id (adjoint S w) := rfl
    have h_norm : ∀ v : V, ‖S v‖ = ‖v‖ :=
      (adjoint_comp_self_eq_id_iff_norm S).mp h_left
    exact ⟨bijective_of_norm_preserving S h_norm, h_norm⟩
  exact ⟨h_ab, h_bc, h_cd, h_de, h_ef, h_fa⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem admits a non-trivial unitary operator on `EuclideanSpace ℝ (Fin 2)`,
namely the identity operator, with a non-empty space and two distinct vectors.
-/
lemma equivalent_characterizations_of_unitary_operators_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Function.Bijective S ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖S v‖ = ‖v‖) ∧
      (∃ u v : EuclideanSpace ℝ (Fin 2), u ≠ v) := by
  refine ⟨LinearMap.id, Function.bijective_id, fun _ => rfl, ?_⟩
  refine ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, ?_⟩
  intro h_eq
  have h0 := congr_fun (congr_arg WithLp.ofLp h_eq) 0
  simp at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_unitary_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_unitary_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
