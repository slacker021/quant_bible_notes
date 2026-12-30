-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 2 - The Spectral Theorem
# Target: Theorem: Simultaneous Orthonormal Diagonalization of Commuting Families
# Markdown Proof: [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℝ V]`, and `[FiniteDimensional ℝ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a diagonal matrix representation in an orthonormal basis is equivalent
to the basis consisting of eigenvectors.
-/
private lemma diag_iff_orthonormal_eigenbasis
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : Set (V →ₗ[ℝ] V))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) :
    (∀ T ∈ E, ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) ↔
    (∀ T ∈ E, ∃ μ : Fin (Module.finrank ℝ V) → ℝ, ∀ k, T (b k) = μ k • b k) := by
  constructor
  · intro h_diag T hT
    refine ⟨fun k => LinearMap.toMatrix b.toBasis b.toBasis T k k, ?_⟩
    intro k
    have h_sum := (b.toBasis.sum_repr (T (b k))).symm
    rw [h_sum, Finset.sum_eq_single k]
    · simp [LinearMap.toMatrix_apply]
    · intro j _ hj
      have h0 : (b.toBasis.repr (T (b k))) j = 0 := by
        simpa [LinearMap.toMatrix_apply] using h_diag T hT j k hj
      simp [h0]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  · intro h_eig T hT j k hj
    obtain ⟨μ, hμ⟩ := h_eig T hT
    simp [LinearMap.toMatrix_apply, hμ k, hj]

/--
Builds an orthonormal basis of `V` by concatenating orthonormal bases of a
subspace `U` and its orthogonal complement `Uᗮ`, preserving simultaneous
eigenvectors of a family `E`.
-/
private lemma concat_orthonormal_eigenbasis
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : Set (V →ₗ[ℝ] V))
    (U : Submodule ℝ V)
    (hU_pos : 0 < Module.finrank ℝ U)
    (bU : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U)
    (bW : OrthonormalBasis (Fin (Module.finrank ℝ Uᗮ)) ℝ Uᗮ)
    (h_eigU : ∀ T ∈ E, ∃ μ : Fin (Module.finrank ℝ U) → ℝ,
      ∀ k, T (bU k : V) = μ k • (bU k : V))
    (h_eigW : ∀ T ∈ E, ∃ ν : Fin (Module.finrank ℝ Uᗮ) → ℝ,
      ∀ k, T (bW k : V) = ν k • (bW k : V)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ T ∈ E, ∃ μ : Fin (Module.finrank ℝ V) → ℝ, ∀ k, T (b k) = μ k • b k := by
  let m := Module.finrank ℝ U
  let k := Module.finrank ℝ Uᗮ
  have h_dim : m + k = Module.finrank ℝ V := by
    exact Submodule.finrank_add_finrank_orthogonal U
  let e_sum : Fin m ⊕ Fin k ≃ Fin (Module.finrank ℝ V) :=
    finSumFinEquiv.trans (finCongr h_dim)
  let v : Fin m ⊕ Fin k → V := Sum.elim (fun i => (bU i : V)) (fun j => (bW j : V))
  have h_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        simp only [v, Sum.elim_inl, Sum.inl.injEq]
        exact (orthonormal_iff_ite.mp bU.orthonormal) i i'
      | inr j =>
        simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
        exact U.inner_right_of_mem_orthogonal (bU i).property (bW j).property
    | inr j =>
      cases b with
      | inl i =>
        simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ite_false]
        exact U.inner_left_of_mem_orthogonal (bU i).property (bW j).property
      | inr j' =>
        simp only [v, Sum.elim_inr, Sum.inr.injEq]
        exact (orthonormal_iff_ite.mp bW.orthonormal) j j'
  have h_card : Fintype.card (Fin m ⊕ Fin k) = Module.finrank ℝ V := by
    simp [h_dim]
  haveI : Nonempty (Fin m ⊕ Fin k) := ⟨Sum.inl ⟨0, hU_pos⟩⟩
  let b_lin : Module.Basis (Fin m ⊕ Fin k) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank h_on.linearIndependent h_card
  let b_sum : OrthonormalBasis (Fin m ⊕ Fin k) ℝ V :=
    b_lin.toOrthonormalBasis (by simpa [b_lin] using h_on)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := b_sum.reindex e_sum
  refine ⟨b, ?_⟩
  intro T hT
  obtain ⟨μ, hμ⟩ := h_eigU T hT
  obtain ⟨ν, hν⟩ := h_eigW T hT
  refine ⟨fun idx => Sum.elim μ ν (e_sum.symm idx), ?_⟩
  intro idx
  rw [show b idx = b_sum (e_sum.symm idx) by simp [b]]
  cases hs : e_sum.symm idx with
  | inl i =>
    simpa [b_sum, b_lin, v, hs] using hμ i
  | inr j =>
    simpa [b_sum, b_lin, v, hs] using hν j

/--
Inductive core of the reverse direction for the real case, proved by strong
induction on `n = Module.finrank ℝ V`.
-/
private lemma real_simultaneous_diag_aux :
    ∀ n : ℕ,
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = n →
    ∀ (E : Set (V →ₗ[ℝ] V)),
    (∀ T ∈ E, T.IsSymmetric) →
    (∀ S ∈ E, ∀ T ∈ E, S ∘ₗ T = T ∘ₗ S) →
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ T ∈ E, ∃ μ : Fin (Module.finrank ℝ V) → ℝ, ∀ k, T (b k) = μ k • b k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ h_dim E h_symm h_comm
    -- Case 1: Every operator in `E` is a scalar multiple of the identity.
    by_cases h_scalar : ∀ T ∈ E, ∃ c : ℝ, T = c • LinearMap.id
    · refine ⟨stdOrthonormalBasis ℝ V, ?_⟩
      intro T hT
      obtain ⟨c, rfl⟩ := h_scalar T hT
      exact ⟨fun _ => c, fun k => by simp⟩
    -- Case 2: Some operator `T₀ ∈ E` is not a scalar multiple of the identity.
    · push Not at h_scalar
      obtain ⟨T₀, hT₀_mem, hT₀_ns⟩ := h_scalar
      have h_pos : 0 < Module.finrank ℝ V := by
        by_contra h0
        push Not at h0
        have h_eq0 : Module.finrank ℝ V = 0 := Nat.eq_zero_of_le_zero h0
        have : Subsingleton V := Module.finrank_zero_iff.mp h_eq0
        exact hT₀_ns 0 (Subsingleton.elim _ _)
      have hT₀_symm : T₀.IsSymmetric := h_symm T₀ hT₀_mem
      let μ : ℝ := hT₀_symm.eigenvalues rfl ⟨0, h_pos⟩
      let v₀ : V := hT₀_symm.eigenvectorBasis rfl ⟨0, h_pos⟩
      have hv₀_eig : T₀ v₀ = μ • v₀ := hT₀_symm.apply_eigenvectorBasis rfl ⟨0, h_pos⟩
      have hv₀_ne : v₀ ≠ 0 := (hT₀_symm.eigenvectorBasis rfl).orthonormal.ne_zero ⟨0, h_pos⟩
      let U : Submodule ℝ V := Module.End.eigenspace T₀ μ
      have hU_ne_bot : U ≠ ⊥ := by
        intro h_bot
        have hv₀_mem : v₀ ∈ U := by
          rw [Module.End.mem_eigenspace_iff]
          exact hv₀_eig
        rw [h_bot] at hv₀_mem
        exact hv₀_ne hv₀_mem
      have hU_ne_top : U ≠ ⊤ := by
        intro h_top
        apply hT₀_ns μ
        ext x
        have hx : x ∈ U := by rw [h_top]; trivial
        rw [Module.End.mem_eigenspace_iff] at hx
        simpa using hx
      have hU_pos : 0 < Module.finrank ℝ U :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU_ne_bot)
      have hU_lt : Module.finrank ℝ U < n := by
        rw [← h_dim]
        exact Submodule.finrank_lt hU_ne_top
      have h_sum_dim : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = n := by
        rw [← h_dim]
        exact Submodule.finrank_add_finrank_orthogonal U
      have hW_lt : Module.finrank ℝ Uᗮ < n := by omega
      -- Invariance of `U` and `Uᗮ` under every `S ∈ E`.
      have h_inv_U : ∀ S ∈ E, ∀ x ∈ U, S x ∈ U := by
        intro S hS x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have hc : T₀ (S x) = S (T₀ x) :=
          congrFun (congrArg DFunLike.coe (h_comm T₀ hT₀_mem S hS)) x
        calc
          T₀ (S x) = S (T₀ x) := hc
          _ = S (μ • x) := by rw [hx]
          _ = μ • S x := map_smul S μ x
      have h_inv_W : ∀ S ∈ E, ∀ y ∈ Uᗮ, S y ∈ Uᗮ := by
        intro S hS y hy x hx
        have hS_symm : S.IsSymmetric := h_symm S hS
        rw [← hS_symm x y]
        exact hy (S x) (h_inv_U S hS x hx)
      -- Restricted families on `U` and `Uᗮ`.
      let EU : Set (U →ₗ[ℝ] U) := {R | ∃ S ∈ E, ∀ u : U, (R u : V) = S (u : V)}
      let EW : Set (Uᗮ →ₗ[ℝ] Uᗮ) := {R | ∃ S ∈ E, ∀ w : Uᗮ, (R w : V) = S (w : V)}
      have h_symm_U : ∀ R ∈ EU, R.IsSymmetric := by
        rintro R ⟨S, hS, hR⟩ u₁ u₂
        change inner ℝ (R u₁ : V) (u₂ : V) = inner ℝ (u₁ : V) (R u₂ : V)
        rw [hR u₁, hR u₂]
        exact h_symm S hS (u₁ : V) (u₂ : V)
      have h_comm_U : ∀ R₁ ∈ EU, ∀ R₂ ∈ EU, R₁ ∘ₗ R₂ = R₂ ∘ₗ R₁ := by
        rintro R₁ ⟨S₁, hS₁, hR₁⟩ R₂ ⟨S₂, hS₂, hR₂⟩
        ext u
        change (R₁ (R₂ u) : V) = (R₂ (R₁ u) : V)
        rw [hR₁ (R₂ u), hR₂ u, hR₂ (R₁ u), hR₁ u]
        exact congrFun (congrArg DFunLike.coe (h_comm S₁ hS₁ S₂ hS₂)) (u : V)
      have h_symm_W : ∀ R ∈ EW, R.IsSymmetric := by
        rintro R ⟨S, hS, hR⟩ w₁ w₂
        change inner ℝ (R w₁ : V) (w₂ : V) = inner ℝ (w₁ : V) (R w₂ : V)
        rw [hR w₁, hR w₂]
        exact h_symm S hS (w₁ : V) (w₂ : V)
      have h_comm_W : ∀ R₁ ∈ EW, ∀ R₂ ∈ EW, R₁ ∘ₗ R₂ = R₂ ∘ₗ R₁ := by
        rintro R₁ ⟨S₁, hS₁, hR₁⟩ R₂ ⟨S₂, hS₂, hR₂⟩
        ext w
        change (R₁ (R₂ w) : V) = (R₂ (R₁ w) : V)
        rw [hR₁ (R₂ w), hR₂ w, hR₂ (R₁ w), hR₁ w]
        exact congrFun (congrArg DFunLike.coe (h_comm S₁ hS₁ S₂ hS₂)) (w : V)
      -- Apply inductive hypothesis to `U` and `Uᗮ`.
      obtain ⟨bU, hbU⟩ := ih (Module.finrank ℝ U) hU_lt U rfl EU h_symm_U h_comm_U
      obtain ⟨bW, hbW⟩ := ih (Module.finrank ℝ Uᗮ) hW_lt Uᗮ rfl EW h_symm_W h_comm_W
      have h_eigU : ∀ S ∈ E, ∃ ν : Fin (Module.finrank ℝ U) → ℝ,
          ∀ i, S (bU i : V) = ν i • (bU i : V) := by
        intro S hS
        let RS : U →ₗ[ℝ] U := S.restrict (h_inv_U S hS)
        have hRS_mem : RS ∈ EU := ⟨S, hS, fun _ => rfl⟩
        obtain ⟨ν, hν⟩ := hbU RS hRS_mem
        refine ⟨ν, fun i => ?_⟩
        exact congrArg Subtype.val (hν i)
      have h_eigW : ∀ S ∈ E, ∃ ν : Fin (Module.finrank ℝ Uᗮ) → ℝ,
          ∀ j, S (bW j : V) = ν j • (bW j : V) := by
        intro S hS
        let RS : Uᗮ →ₗ[ℝ] Uᗮ := S.restrict (h_inv_W S hS)
        have hRS_mem : RS ∈ EW := ⟨S, hS, fun _ => rfl⟩
        obtain ⟨ν, hν⟩ := hbW RS hRS_mem
        refine ⟨ν, fun j => ?_⟩
        exact congrArg Subtype.val (hν j)
      exact concat_orthonormal_eigenbasis E U hU_pos bU bW h_eigU h_eigW

-- Zone 5: Primary Target Theorem
/--
Establishes simultaneous orthonormal diagonalization for a family `E` of linear
operators on a finite-dimensional real inner product space `V`:
there exists an orthonormal basis of `V` with respect to which every `T ∈ E`
has a diagonal matrix if and only if every `T ∈ E` is self-adjoint (`IsSymmetric`)
and all operators in `E` pairwise commute.
-/
theorem simultaneous_orthonormal_diagonalization_real
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (E : Set (V →ₗ[ℝ] V)) :
    (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V,
      ∀ T ∈ E, ∀ j k, j ≠ k → LinearMap.toMatrix b.toBasis b.toBasis T j k = 0) ↔
    ((∀ T ∈ E, T.IsSymmetric) ∧ (∀ S ∈ E, ∀ T ∈ E, S ∘ₗ T = T ∘ₗ S)) := by
  constructor
  -- Forward direction: simultaneous diagonalization implies self-adjointness and commutativity.
  · rintro ⟨b, h_diag⟩
    have h_eig := (diag_iff_orthonormal_eigenbasis E b).mp h_diag
    refine ⟨?_, ?_⟩
    · intro T hT x y
      obtain ⟨μ, hμ⟩ := h_eig T hT
      rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left,
        inner_smul_right, hμ, RCLike.conj_to_real]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hjk : k = j
      · subst hjk
        ring
      · simp [b.orthonormal.2 hjk]
    · intro S hS T hT
      obtain ⟨μS, hμS⟩ := h_eig S hS
      obtain ⟨μT, hμT⟩ := h_eig T hT
      apply b.toBasis.ext
      intro k
      simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, hμT k, map_smul, hμS k,
        smul_smul, mul_comm]
  -- Reverse direction: commuting self-adjoint family admits a simultaneous orthonormal eigenbasis.
  · rintro ⟨h_symm, h_comm⟩
    obtain ⟨b, h_eig⟩ := real_simultaneous_diag_aux (Module.finrank ℝ V) V rfl E h_symm h_comm
    exact ⟨b, (diag_iff_orthonormal_eigenbasis E b).mpr h_eig⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `simultaneous_orthonormal_diagonalization_real`
are jointly satisfied by two distinct commuting self-adjoint operators on `ℝ²`:
`S(x₁, x₂) = (2x₁ + x₂, x₁ + 2x₂)` and `T(x₁, x₂) = (3x₁ - x₂, -x₁ + 3x₂)`.
-/
lemma simultaneous_orthonormal_diagonalization_real_witness :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))),
      E.Nonempty ∧
      (∀ T ∈ E, T.IsSymmetric) ∧
      (∀ S ∈ E, ∀ T ∈ E, S ∘ₗ T = T ∘ₗ S) ∧
      (∃ S ∈ E, ∃ T ∈ E, S ≠ T) := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![3 * x 0 - x 1, -x 0 + 3 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  have hS_symm : S.IsSymmetric := by
    intro x y
    simp only [S, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hT_symm : T.IsSymmetric := by
    intro x y
    simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_ST : S ∘ₗ T = T ∘ₗ S := by
    ext x i
    fin_cases i <;>
      simp [S, T, LinearMap.comp_apply] <;> ring
  refine ⟨{S, T}, ⟨S, Set.mem_insert S {T}⟩, ?_, ?_, ?_⟩
  · intro R hR
    rcases hR with rfl | rfl
    · exact hS_symm
    · exact hT_symm
  · intro R₁ hR₁ R₂ hR₂
    rcases hR₁ with rfl | rfl <;> rcases hR₂ with rfl | rfl
    · rfl
    · exact h_ST
    · exact h_ST.symm
    · rfl
  · refine ⟨S, Set.mem_insert S {T}, T, Set.mem_insert_of_mem S rfl, ?_⟩
    intro h_eq
    have h_app := congrFun (congrArg DFunLike.coe h_eq) (WithLp.toLp 2 ![1, 0])
    have h0 := congrArg (fun v => v 0) h_app
    simp [S, T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.simultaneous_orthonormal_diagonalization_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_diagonalization_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.simultaneous_orthonormal_diagonalization_real_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms simultaneous_orthonormal_diagonalization_real_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
