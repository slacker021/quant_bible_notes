-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.BilinearityAndZeroVanishing

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Non-Subspace Geometry of Elementary Tensors and Rank-One Identification
# Markdown Proof:
  [[Proof of Non-Subspace Geometry of Elementary Tensors and Rank-One Identification]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  The tensor product space `V ⊗ W := ℬ(V', W')` is modeled as
  `Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 W →ₗ[𝔽] 𝔽`, reusing `elemTensor` from
  `BilinearityAndZeroVanishing`.
  For `𝔽ᵐ ⊗ 𝔽ⁿ ≅ 𝔽^{m, n}`, the coordinate isomorphism `tensorToMatrix` sends a
  bilinear functional `T` to the matrix `A` with entries `A j k = T (proj j) (proj k)`,
  and its inverse sends `A` to `∑ k, ∑ j, A j k • (e_j ⊗ f_k)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Definition and Core Theorems

/-- The set of elementary tensors `ℰ(V, W) := {v ⊗ w : (v, w) ∈ V × W}` in `V ⊗ W`. -/
def elemTensorSet (𝔽 : Type*) (V W : Type*)
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W] :
    Set (Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 W →ₗ[𝔽] 𝔽) :=
  {T | ∃ (v : V) (w : W), T = elemTensor 𝔽 v w}

/--
Given a linearly independent list `(e₀, e₁)` in `V`, there exist dual functionals
`φ₀, φ₁ ∈ V'` with `φ_r(e_j) = δ_{r, j}`.
-/
theorem exists_dual_pair_of_linearIndependent_two (𝔽 : Type*) {V : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {e : Fin 2 → V} (he : LinearIndependent 𝔽 e) :
    ∃ φ : Fin 2 → Module.Dual 𝔽 V,
      ∀ r j : Fin 2, φ r (e j) = if r = j then 1 else 0 := by
  classical
  have hne : ∀ r j : Fin 2, r ≠ j → e r ≠ e j := fun _ _ h heq => h (he.injective heq)
  let s : Set V := Set.range e
  have hs : LinearIndependent 𝔽 ((↑) : s → V) := by
    have hcomp := he.comp (Equiv.ofInjective e he.injective).symm
      (Equiv.ofInjective e he.injective).symm.injective
    convert hcomp using 1
    ext ⟨x, hx⟩
    exact congrArg Subtype.val
      ((Equiv.ofInjective e he.injective).apply_symm_apply ⟨x, hx⟩).symm
  let b := Module.Basis.extend hs
  refine ⟨fun r => b.coord ⟨e r, Module.Basis.subset_extend hs ⟨r, rfl⟩⟩, fun r j => ?_⟩
  simp only [Module.Basis.coord_apply]
  have hb : b ⟨e j, Module.Basis.subset_extend hs ⟨j, rfl⟩⟩ = e j :=
    congrFun (Module.Basis.coe_extend hs) _
  rw [← hb, b.repr_self]
  by_cases h : r = j
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne]
    · simp [h]
    · intro heq
      exact hne r j h (congrArg Subtype.val heq)

/--
If `(e₀, e₁)` is linearly independent in `V` and `(f₀, f₁)` is linearly independent in `W`,
then `e₀ ⊗ f₀ + e₁ ⊗ f₁ ∉ ℰ(V, W)`.
-/
theorem sum_elemTensor_not_mem_elemTensorSet (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    {e : Fin 2 → V} (he : LinearIndependent 𝔽 e)
    {f : Fin 2 → W} (hf : LinearIndependent 𝔽 f) :
    elemTensor 𝔽 (e 0) (f 0) + elemTensor 𝔽 (e 1) (f 1) ∉ elemTensorSet 𝔽 V W := by
  rintro ⟨v, w, h⟩
  obtain ⟨φ, hφ⟩ := exists_dual_pair_of_linearIndependent_two 𝔽 he
  obtain ⟨τ, hτ⟩ := exists_dual_pair_of_linearIndependent_two 𝔽 hf
  have h11 : φ 0 v * τ 0 w = 1 := by
    have := congrArg (fun T => T (φ 0) (τ 0)) h
    simpa [elemTensor_apply, hφ, hτ] using this.symm
  have h22 : φ 1 v * τ 1 w = 1 := by
    have := congrArg (fun T => T (φ 1) (τ 1)) h
    simpa [elemTensor_apply, hφ, hτ] using this.symm
  have h12 : φ 0 v * τ 1 w = 0 := by
    have := congrArg (fun T => T (φ 0) (τ 1)) h
    simpa [elemTensor_apply, hφ, hτ] using this.symm
  have h21 : φ 1 v * τ 0 w = 0 := by
    have := congrArg (fun T => T (φ 1) (τ 0)) h
    simpa [elemTensor_apply, hφ, hτ] using this.symm
  have hprod : (1 : 𝔽) = 0 := by
    calc (1 : 𝔽)
        = (φ 0 v * τ 0 w) * (φ 1 v * τ 1 w) := by rw [h11, h22, mul_one]
      _ = (φ 0 v * τ 1 w) * (φ 1 v * τ 0 w) := by ring
      _ = 0 := by rw [h12, h21, mul_zero]
  exact one_ne_zero hprod

/--
**Non-Subspace Geometry of Elementary Tensors.**
If `dim V > 1` and `dim W > 1`, then `ℰ(V, W)` is not a subspace of `V ⊗ W`
(in particular, `ℰ(V, W) ≠ Set.univ`).
-/
theorem elemTensorSet_not_subspace (𝔽 : Type*) (V W : Type*)
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (hV : 1 < Module.finrank 𝔽 V) (hW : 1 < Module.finrank 𝔽 W) :
    ¬ ∃ S : Submodule 𝔽 (Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 W →ₗ[𝔽] 𝔽),
        (S : Set _) = elemTensorSet 𝔽 V W := by
  rintro ⟨S, hS⟩
  let bV := Module.finBasis 𝔽 V
  let bW := Module.finBasis 𝔽 W
  let iV : Fin 2 ↪ Fin (Module.finrank 𝔽 V) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hV⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let iW : Fin 2 ↪ Fin (Module.finrank 𝔽 W) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hW⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let e : Fin 2 → V := bV ∘ iV
  let f : Fin 2 → W := bW ∘ iW
  have he : LinearIndependent 𝔽 e := bV.linearIndependent.comp iV iV.injective
  have hf : LinearIndependent 𝔽 f := bW.linearIndependent.comp iW iW.injective
  have h0 : elemTensor 𝔽 (e 0) (f 0) ∈ S := by
    rw [← SetLike.mem_coe, hS]
    exact ⟨e 0, f 0, rfl⟩
  have h1 : elemTensor 𝔽 (e 1) (f 1) ∈ S := by
    rw [← SetLike.mem_coe, hS]
    exact ⟨e 1, f 1, rfl⟩
  have hsum : elemTensor 𝔽 (e 0) (f 0) + elemTensor 𝔽 (e 1) (f 1) ∈ elemTensorSet 𝔽 V W := by
    rw [← hS]
    exact S.add_mem h0 h1
  exact sum_elemTensor_not_mem_elemTensorSet 𝔽 he hf hsum

/--
The coordinate linear isomorphism `Θ : 𝔽ᵐ ⊗ 𝔽ⁿ ≃ₗ[𝔽] Matrix (Fin m) (Fin n) 𝔽`
sending `T` to the matrix `(T (proj j) (proj k))_{j, k}` and `A` to
`∑ k, ∑ j, A j k • (e_j ⊗ f_k)`.
-/
def tensorToMatrix (𝔽 : Type*) (m n : ℕ) [Field 𝔽] :
    (Module.Dual 𝔽 (Fin m → 𝔽) →ₗ[𝔽] Module.Dual 𝔽 (Fin n → 𝔽) →ₗ[𝔽] 𝔽) ≃ₗ[𝔽]
      Matrix (Fin m) (Fin n) 𝔽 where
  toFun T := Matrix.of fun j k => T (LinearMap.proj j) (LinearMap.proj k)
  invFun A := ∑ k : Fin n, ∑ j : Fin m, A j k • elemTensor 𝔽 (Pi.single j 1) (Pi.single k 1)
  map_add' T₁ T₂ := by ext j k; simp
  map_smul' c T := by ext j k; simp
  left_inv T := by
    ext φ τ
    have hφ : φ = ∑ j : Fin m, φ (Pi.single j 1) • LinearMap.proj j := by
      apply LinearMap.ext; intro u
      have hu : u = ∑ j : Fin m, u j • Pi.single j (1 : 𝔽) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp [map_sum, map_smul, mul_comm]
    have hτ : τ = ∑ k : Fin n, τ (Pi.single k 1) • LinearMap.proj k := by
      apply LinearMap.ext; intro u
      have hu : u = ∑ k : Fin n, u k • Pi.single k (1 : 𝔽) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      simp [map_sum, map_smul, mul_comm]
    calc
      (∑ k : Fin n, ∑ j : Fin m,
          (T (LinearMap.proj j) (LinearMap.proj k)) •
            elemTensor 𝔽 (Pi.single j 1) (Pi.single k 1)) φ τ
          = ∑ k : Fin n, ∑ j : Fin m,
              T (LinearMap.proj j) (LinearMap.proj k) *
                (φ (Pi.single j 1) * τ (Pi.single k 1)) := by
            simp [elemTensor_apply]
      _ = ∑ k : Fin n, ∑ j : Fin m,
            φ (Pi.single j 1) * τ (Pi.single k 1) * T (LinearMap.proj j) (LinearMap.proj k) := by
            congr 1; ext k; congr 1; ext j; ring
      _ = T (∑ j : Fin m, φ (Pi.single j 1) • LinearMap.proj j)
            (∑ k : Fin n, τ (Pi.single k 1) • LinearMap.proj k) := by
            simp [map_sum, map_smul, Finset.mul_sum, mul_assoc, mul_left_comm]
      _ = T φ τ := by rw [← hφ, ← hτ]
  right_inv A := by
    ext j k
    simp [elemTensor_apply, Pi.single_apply]

/-- On an elementary tensor, `tensorToMatrix 𝔽 m n (v ⊗ w)` has `(j, k)`-entry `v j * w k`. -/
@[simp]
theorem tensorToMatrix_elemTensor (𝔽 : Type*) (m n : ℕ) [Field 𝔽]
    (v : Fin m → 𝔽) (w : Fin n → 𝔽) :
    tensorToMatrix 𝔽 m n (elemTensor 𝔽 v w) = Matrix.of (fun j k => v j * w k) := by
  ext j k
  simp [tensorToMatrix, elemTensor_apply]

/--
**Rank-One Identification of `𝔽ᵐ ⊗ 𝔽ⁿ` with `𝔽^{m, n}`.**
Under the coordinate isomorphism `tensorToMatrix`, the set of elementary tensors
`ℰ(𝔽ᵐ, 𝔽ⁿ)` maps precisely onto the set of `m × n` matrices over `𝔽` of rank at most `1`.
-/
theorem tensorToMatrix_image_elemTensorSet (𝔽 : Type*) (m n : ℕ) [Field 𝔽] :
    tensorToMatrix 𝔽 m n '' elemTensorSet 𝔽 (Fin m → 𝔽) (Fin n → 𝔽) =
      {A : Matrix (Fin m) (Fin n) 𝔽 | A.rank ≤ 1} := by
  ext A
  constructor
  · rintro ⟨_, ⟨v, w, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, tensorToMatrix_elemTensor]
    have hle : LinearMap.range (Matrix.of (fun j k => v j * w k)).mulVecLin ≤
        Submodule.span 𝔽 {v} := by
      rintro _ ⟨x, rfl⟩
      have hx : (Matrix.of (fun j k => v j * w k)).mulVecLin x =
          (∑ k : Fin n, w k * x k) • v := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        congr 1; ext k; ring
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc (Matrix.of (fun j k => v j * w k)).rank
        = Module.finrank 𝔽 (LinearMap.range (Matrix.of (fun j k => v j * w k)).mulVecLin) := by
          rw [Matrix.rank, Matrix.cRank, Module.finrank,
            ← Matrix.range_mulVecLin (Matrix.of (fun j k => v j * w k))]
      _ ≤ Module.finrank 𝔽 (Submodule.span 𝔽 {v}) := Submodule.finrank_mono hle
      _ ≤ 1 := by
          simpa using finrank_span_le_card ({v} : Set (Fin m → 𝔽))
  · intro hrank
    simp only [Set.mem_ofPred_eq] at hrank
    have hrank' : Module.finrank 𝔽 (LinearMap.range A.mulVecLin) ≤ 1 := by
      have heq : A.rank = Module.finrank 𝔽 (LinearMap.range A.mulVecLin) := by
        rw [Matrix.rank, Matrix.cRank, Module.finrank, ← Matrix.range_mulVecLin A]
      linarith
    by_cases h0 : Module.finrank 𝔽 (LinearMap.range A.mulVecLin) = 0
    · have hrange_bot : LinearMap.range A.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      refine ⟨elemTensor 𝔽 0 0, ⟨0, 0, rfl⟩, ?_⟩
      ext j k
      simp only [tensorToMatrix_elemTensor, Matrix.of_apply, Pi.zero_apply, zero_mul]
      have hcol : A.mulVecLin (Pi.single k 1) = 0 := by
        have hmem : A.mulVecLin (Pi.single k 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
        rwa [hrange_bot, Submodule.mem_bot] at hmem
      have hj := congrFun hcol j
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hj.symm
    · have h1 : Module.finrank 𝔽 (LinearMap.range A.mulVecLin) = 1 :=
        le_antisymm hrank' (Nat.pos_of_ne_zero h0)
      obtain ⟨u, hu_mem, hu_span⟩ := finrank_eq_one_iff'.mp h1
      let v : Fin m → 𝔽 := u.val
      have hw_ex : ∀ k : Fin n, ∃ c : 𝔽, c • v = fun j => A j k := by
        intro k
        have hmem : A.mulVecLin (Pi.single k 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
        obtain ⟨c, hc⟩ := hu_span ⟨A.mulVecLin (Pi.single k 1), hmem⟩
        refine ⟨c, ?_⟩
        ext j
        have hj := congrFun (congrArg Subtype.val hc) j
        simpa [v, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hj
      choose w hw using hw_ex
      refine ⟨elemTensor 𝔽 v w, ⟨v, w, rfl⟩, ?_⟩
      ext j k
      simp only [tensorToMatrix_elemTensor, Matrix.of_apply]
      have hj := congrFun (hw k) j
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hj

/--
**Non-Vacuity Witness.**
For `𝔽 = ℝ` and `V = W = ℝ²` with standard bases `e_j = f_j = Pi.single j 1`,
`e₀ ⊗ f₀, e₁ ⊗ f₁ ∈ ℰ(ℝ², ℝ²)`, `e₀ ⊗ f₀ + e₁ ⊗ f₁ ∉ ℰ(ℝ², ℝ²)`,
its matrix image is `I₂`, and `rank I₂ = 2`.
-/
theorem nonSubspaceGeometryRankOne_witness :
    let e : Fin 2 → (Fin 2 → ℝ) := fun j => Pi.single j 1
    elemTensor ℝ (e 0) (e 0) ∈ elemTensorSet ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ∧
    elemTensor ℝ (e 1) (e 1) ∈ elemTensorSet ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ∧
    elemTensor ℝ (e 0) (e 0) + elemTensor ℝ (e 1) (e 1) ∉
      elemTensorSet ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ∧
    tensorToMatrix ℝ 2 2 (elemTensor ℝ (e 0) (e 0) + elemTensor ℝ (e 1) (e 1)) = 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
  intro e
  have he : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrFun hc i
    simpa [e, Finset.sum_apply, Pi.single_apply] using this
  refine ⟨⟨e 0, e 0, rfl⟩, ⟨e 1, e 1, rfl⟩,
    sum_elemTensor_not_mem_elemTensorSet ℝ he he, ?_, ?_⟩
  · ext j k
    simp only [Fin.isValue, map_add, tensorToMatrix_elemTensor, Matrix.add_apply, Matrix.of_apply,
      e, Matrix.one_apply, Pi.single_apply]
    fin_cases j <;> fin_cases k <;> simp
  · rw [Matrix.rank_one]
    simp

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
