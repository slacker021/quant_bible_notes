-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 2
# Target: Theorem: Simultaneous Orthonormal Triangularization of Commuting Complex Families
# Markdown Proof: [[Proof of Simultaneous Orthonormal Triangularization of Commuting Complex Families]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is `ℂ`, the finite-dimensional complex inner product space is modeled by
  `[NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]`, and the
  pairwise commuting family is modeled by `E : Set (V →ₗ[ℂ] V)` with
  `∀ S ∈ E, ∀ T ∈ E, S.comp T = T.comp S`. An orthonormal basis of length `n = dim V` is
  modeled by `OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V`, and upper triangularity of
  the matrix of `T` is modeled by
  `∀ i j, j < i → (LinearMap.toMatrix e.toBasis e.toBasis T) i j = 0`.
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`,
  `FiniteDimensional`, and `ℂ` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Zone 4: Private Helpers (Common Eigenvector and Inductive Orthonormal Triangularization)

/--
In a finite-dimensional complex vector space, every pairwise commuting family of linear
operators leaving a nonzero subspace `W` invariant admits a nonzero common eigenvector in `W`.
-/
private lemma exists_common_eigenvector_in_subspace
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (E : Set (V →ₗ[ℂ] V))
    (hcomm : ∀ S ∈ E, ∀ T ∈ E, S.comp T = T.comp S) :
    ∀ k : ℕ, ∀ W : Submodule ℂ V,
      Module.finrank ℂ W = k →
      W ≠ ⊥ →
      (∀ T ∈ E, ∀ w ∈ W, T w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ T ∈ E, ∃ μ : ℂ, T v = μ • v := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro W hk hWne hWinv
    by_cases hscalar : ∀ T ∈ E, ∃ μ : ℂ, ∀ w ∈ W, T w = μ • w
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      refine ⟨v, hvW, hv0, ?_⟩
      intro T hT
      obtain ⟨μ, hμ⟩ := hscalar T hT
      exact ⟨μ, hμ v hvW⟩
    · push_neg at hscalar
      obtain ⟨T₀, hT₀E, hT₀notscalar⟩ := hscalar
      let f : Module.End ℂ W := T₀.restrict (hWinv T₀ hT₀E)
      haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
      obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue f
      let W' : Submodule ℂ V :=
        W ⊓ LinearMap.ker (T₀ - μ • LinearMap.id)
      have hW'_le : W' ≤ W := inf_le_left
      have hW'_ne : W' ≠ ⊥ := by
        obtain ⟨w, hw⟩ := hμ_eig.exists_hasEigenvector
        have hw0 : (w : V) ≠ 0 := by
          intro h0
          exact hw.2 (Subtype.ext h0)
        have hfw : T₀ (w : V) = μ • (w : V) := by
          have := congr_arg Subtype.val hw.apply_eq_smul
          simpa [f] using this
        have hwW' : (w : V) ∈ W' := by
          refine ⟨w.2, ?_⟩
          simpa [sub_eq_zero] using hfw
        intro hbot
        rw [hbot] at hwW'
        exact hw0 hwW'
      have hW'_lt : W' < W := by
        refine lt_of_le_of_ne hW'_le ?_
        intro heq
        obtain ⟨w, hwW, hwne⟩ := hT₀notscalar μ
        have hw' : w ∈ LinearMap.ker (T₀ - μ • LinearMap.id) := by
          have : w ∈ W' := heq.symm ▸ hwW
          exact this.2
        have hsub : T₀ w - μ • w = 0 := by simpa using hw'
        exact hwne (sub_eq_zero.mp hsub)
      have hfin_lt : Module.finrank ℂ W' < k := by
        rw [← hk]
        exact Submodule.finrank_lt_finrank_of_lt hW'_lt
      have hW'_inv : ∀ T ∈ E, ∀ w ∈ W', T w ∈ W' := by
        intro T hT w ⟨hwW, hwker⟩
        refine ⟨hWinv T hT w hwW, ?_⟩
        have hTw : T₀ w = μ • w := by
          have hsub : T₀ w - μ • w = 0 := by simpa using hwker
          exact sub_eq_zero.mp hsub
        have hc : T₀ (T w) = T (T₀ w) := by
          have := congr_arg (fun g : V →ₗ[ℂ] V => g w) (hcomm T₀ hT₀E T hT)
          simpa using this
        have : T₀ (T w) = μ • T w := by rw [hc, hTw, map_smul]
        simpa [sub_eq_zero] using this
      obtain ⟨v, hvW', hv0, hveig⟩ := ih (Module.finrank ℂ W') hfin_lt W' rfl hW'_ne hW'_inv
      exact ⟨v, hW'_le hvW', hv0, hveig⟩

/--
Inductive helper: in any finite-dimensional complex inner product space of dimension `k`,
a pairwise commuting family `E` admits an orthonormal basis indexed by `Fin k` in which
every `T ∈ E` is upper triangular (expressed via inner products `⟪e i, T (e j)⟫_ℂ = 0`
for `j < i`).
-/
private lemma exists_orthonormal_triangular_aux :
    ∀ k : ℕ, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V],
      Module.finrank ℂ V = k →
      ∀ (E : Set (V →ₗ[ℂ] V)),
        (∀ S ∈ E, ∀ T ∈ E, S.comp T = T.comp S) →
        ∃ e : OrthonormalBasis (Fin k) ℂ V,
          ∀ T ∈ E, ∀ i j : Fin k, j < i →
            inner ℂ (e i) (T (e j)) = 0
  | 0, V, _, _, _, hk, E, _ => by
    refine ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hk), ?_⟩
    intro T _ i
    exact Fin.elim0 i
  | n + 1, V, _, _, _, hk, E, hcomm => by
    by_cases hE : E = ∅
    · refine ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hk), ?_⟩
      intro T hT
      simp [hE] at hT
    · have htop_ne : (⊤ : Submodule ℂ V) ≠ ⊥ := by
        intro hbot
        have h0 : Module.finrank ℂ V = 0 := by
          have := congr_arg (fun W : Submodule ℂ V => Module.finrank ℂ W) hbot
          simpa using this
        omega
      obtain ⟨v, -, hv0, hveig⟩ :=
        exists_common_eigenvector_in_subspace E hcomm (Module.finrank ℂ (⊤ : Submodule ℂ V)) ⊤
          rfl htop_ne (fun _ _ _ _ => trivial)
      let u : V := (‖v‖⁻¹ : ℂ) • v
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      have hu_eig : ∀ T ∈ E, ∃ μ : ℂ, T u = μ • u := by
        intro T hT
        obtain ⟨μ, hμ⟩ := hveig T hT
        refine ⟨μ, ?_⟩
        simp only [u, map_smul, hμ]
        rw [smul_comm]
      let L : Submodule ℂ V := Submodule.span ℂ {u}
      let U : Submodule ℂ V := Lᗮ
      have hL_dim : Module.finrank ℂ L = 1 := by
        have hu0 : u ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hu_norm
          norm_num at hu_norm
        exact finrank_span_singleton hu0
      have hU_dim : Module.finrank ℂ U = n := by
        have hsum : Module.finrank ℂ L + Module.finrank ℂ U = Module.finrank ℂ V :=
          Submodule.finrank_add_finrank_orthogonal L
        omega
      let P : V →ₗ[ℂ] U := U.orthogonalProjection.toLinearMap
      let compress : (V →ₗ[ℂ] V) → (U →ₗ[ℂ] U) := fun T => P.comp (T.comp U.subtype)
      have hP_u : P u = 0 := by
        have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
        have h0 : U.orthogonalProjection u = 0 := by
          rw [Submodule.orthogonalProjection_eq_zero_iff]
          rw [Submodule.orthogonal_orthogonal]
          exact huL
        exact h0
      have hP_decomp : ∀ x : V, ∃ c : ℂ, x = (P x : V) + c • u := by
        intro x
        have hmem : x - (U.orthogonalProjection x : V) ∈ L := by
          have : x - (U.orthogonalProjection x : V) ∈ Uᗮ :=
            Submodule.sub_starProjection_mem_orthogonal x
          simpa [U] using this
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        refine ⟨c, ?_⟩
        have := eq_add_of_sub_eq hc.symm
        simpa [P, add_comm] using this
      have hcomm_U : ∀ S ∈ E, ∀ T ∈ E, (compress S).comp (compress T) =
          (compress T).comp (compress S) := by
        intro S hS T hT
        ext w
        obtain ⟨μS, hμS⟩ := hu_eig S hS
        obtain ⟨μT, hμT⟩ := hu_eig T hT
        have hST_eval : P (S (P (T (w : V)) : V)) = P (S (T (w : V))) := by
          obtain ⟨c, hc⟩ := hP_decomp (T (w : V))
          calc
            P (S (P (T (w : V)) : V))
                = P (S (P (T (w : V)) : V)) + c • (μS • P u) := by simp [hP_u]
            _ = P (S ((P (T (w : V)) : V) + c • u)) := by
              simp [map_add, map_smul, hμS]
            _ = P (S (T (w : V))) := by rw [← hc]
        have hTS_eval : P (T (P (S (w : V)) : V)) = P (T (S (w : V))) := by
          obtain ⟨c, hc⟩ := hP_decomp (S (w : V))
          calc
            P (T (P (S (w : V)) : V))
                = P (T (P (S (w : V)) : V)) + c • (μT • P u) := by simp [hP_u]
            _ = P (T ((P (S (w : V)) : V) + c • u)) := by
              simp [map_add, map_smul, hμT]
            _ = P (T (S (w : V))) := by rw [← hc]
        have hST_eq : S (T (w : V)) = T (S (w : V)) := by
          have := congr_arg (fun g : V →ₗ[ℂ] V => g (w : V)) (hcomm S hS T hT)
          simpa using this
        have := congr_arg Subtype.val (by
          calc
            P (S (P (T (w : V)) : V)) = P (S (T (w : V))) := hST_eval
            _ = P (T (S (w : V))) := by rw [hST_eq]
            _ = P (T (P (S (w : V)) : V)) := hTS_eval.symm)
        simpa [compress] using this
      obtain ⟨e', he'⟩ := exists_orthonormal_triangular_aux n hU_dim (compress '' E) (by
        rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
        exact hcomm_U S hS T hT)
      let f : Fin (n + 1) → V := Fin.cons u (fun i => (e' i : V))
      have hf_ortho : Orthonormal ℂ f := by
        rw [orthonormal_iff_ite]
        intro i j
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero =>
            simp [f, inner_self_eq_norm_sq_to_K, hu_norm]
          | succ j' =>
            simp only [f, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ite_false]
            have hmem : (e' j' : V) ∈ Lᗮ := (e' j').property
            have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
            exact (Submodule.mem_orthogonal L _).mp hmem u huL
        | succ i' =>
          induction j using Fin.cases with
          | zero =>
            simp only [f, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ite_false]
            have hmem : (e' i' : V) ∈ Lᗮ := (e' i').property
            have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
            rw [← inner_conj_symm]
            simp [(Submodule.mem_orthogonal L _).mp hmem u huL]
          | succ j' =>
            simp only [f, Fin.cons_succ, Fin.succ_inj]
            simpa [orthonormal_iff_ite] using (orthonormal_iff_ite.mp e'.orthonormal i' j')
      have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ V := by
        simp [hk]
      let e : OrthonormalBasis (Fin (n + 1)) ℂ V :=
        OrthonormalBasis.mkOfOrthogonalEqBot hf_ortho (by
          have hli : LinearIndependent ℂ f := hf_ortho.linearIndependent
          have hspan : Submodule.span ℂ (Set.range f) = ⊤ :=
            hli.span_eq_top_of_card_eq_finrank hcard
          rw [hspan, Submodule.top_orthogonal_eq_bot])
      refine ⟨e, ?_⟩
      intro T hT i j hij
      have he_eq : ∀ r, e r = f r := by
        intro r
        simp [e]
      rw [he_eq i, he_eq j]
      induction i using Fin.cases with
      | zero =>
        exact absurd hij (not_lt_of_ge (Fin.zero_le j))
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp only [f, Fin.cons_succ, Fin.cons_zero]
          obtain ⟨μ, hμ⟩ := hu_eig T hT
          rw [hμ, inner_smul_right]
          have hmem : (e' i' : V) ∈ Lᗮ := (e' i').property
          have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
          rw [← inner_conj_symm (x := (e' i' : V)) (y := u)]
          simp [(Submodule.mem_orthogonal L _).mp hmem u huL]
        | succ j' =>
          simp only [f, Fin.cons_succ]
          have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
          have hmem : (e' i' : V) ∈ U := (e' i').property
          have hproj : inner ℂ (e' i') (P (T (e' j' : V))) =
              inner ℂ (e' i' : V) (T (e' j' : V)) := by
            obtain ⟨c, hc⟩ := hP_decomp (T (e' j' : V))
            have huL : u ∈ L := Submodule.subset_span (Set.mem_singleton u)
            have h0 : inner ℂ (e' i' : V) u = 0 := by
              rw [← inner_conj_symm]
              simp [(Submodule.mem_orthogonal L _).mp hmem u huL]
            conv_rhs => rw [hc]
            rw [inner_add_right, inner_smul_right, h0, mul_zero, add_zero]
            rfl
          rw [← hproj]
          exact he' (compress T) ⟨T, hT, rfl⟩ i' j' hij'

-- Zone 5: Primary Target Theorem

/--
Simultaneous Orthonormal Triangularization of Commuting Complex Families:
let `V` be a finite-dimensional complex inner product space and let `E` be a pairwise
commuting family of linear operators on `V`. Then there exists an orthonormal basis `e` of
`V` with respect to which the matrix of every `T ∈ E` is upper triangular.
-/
theorem simultaneous_orthonormal_triangularization
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (E : Set (V →ₗ[ℂ] V))
    (hcomm : ∀ S ∈ E, ∀ T ∈ E, S.comp T = T.comp S) :
    ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ T ∈ E, ∀ i j : Fin (Module.finrank ℂ V), j < i →
        LinearMap.toMatrix e.toBasis e.toBasis T i j = 0 := by
  obtain ⟨e, he⟩ := exists_orthonormal_triangular_aux (Module.finrank ℂ V) rfl E hcomm
  refine ⟨e, ?_⟩
  intro T hT i j hij
  rw [LinearMap.toMatrix_apply]
  have hrepr : e.toBasis.repr (T (e.toBasis j)) i = inner ℂ (e i) (T (e j)) := by
    simpa [OrthonormalBasis.coe_toBasis] using (e.repr_apply_apply (T (e j)) i)
  rw [hrepr]
  exact he T hT i j hij

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of `simultaneous_orthonormal_triangularization` are jointly
satisfiable in `EuclideanSpace ℂ (Fin 2)` with the commuting upper-triangular pair
`S(z₁, z₂) = (2z₁ + z₂, 2z₂)` and `T(z₁, z₂) = (z₁ + 3z₂, z₂)`.
-/
lemma simultaneous_orthonormal_triangularization_witness :
    let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![0, 2]]
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 3], ![0, 1]]
    S * T = T * S ∧
    (∀ i j : Fin 2, j < i → S i j = 0) ∧
    (∀ i j : Fin 2, j < i → T i j = 0) := by
  intro S T
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [S]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [T]

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.simultaneous_orthonormal_triangularization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_triangularization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.simultaneous_orthonormal_triangularization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_triangularization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
