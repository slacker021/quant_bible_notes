-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Theorem: Schur's Theorem
# Markdown Proof: [[Proof of Schur's Theorem]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.38
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]` captures a finite-dimensional
  complex inner product space with induced norm. The matrix entry condition
  `∀ i j, j < i → LinearMap.toMatrix b.toBasis b.toBasis T i j = 0` states directly
  that the matrix of `T` with respect to the orthonormal basis `b` is upper triangular.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
For any finite-dimensional complex inner product space of dimension `n`,
every linear operator admits an orthonormal basis in which its matrix is upper triangular.
-/
private lemma schurs_theorem_aux :
    ∀ (n : ℕ)
      (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (_hn : Module.finrank ℂ V = n)
      (T : V →ₗ[ℂ] V),
      ∃ b : OrthonormalBasis (Fin n) ℂ V,
        ∀ i j : Fin n, j < i → LinearMap.toMatrix b.toBasis b.toBasis T i j = 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hn T
    have hb : OrthonormalBasis (Fin 0) ℂ V :=
      (stdOrthonormalBasis ℂ V).reindex (finCongr hn)
    refine ⟨hb, ?_⟩
    intro i
    exact i.elim0
  | succ k ih =>
    intro V _ _ _ hn T
    have h_pos : 0 < Module.finrank ℂ V := by rw [hn]; omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos h_pos
    -- Since ℂ is algebraically closed and V is nontrivial finite-dimensional, T has an eigenvalue.
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv_eig.2
    have hTv : T v = μ • v := hv_eig.apply_eq_smul
    -- Normalize v to a unit eigenvector e₀.
    have hnorm_pos : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e₀ : V := (‖v‖⁻¹ : ℂ) • v
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul]
      field_simp [hnorm_pos.ne']
    have hTe₀ : T e₀ = μ • e₀ := by
      dsimp only [e₀]
      rw [map_smul, hTv, smul_comm]
    -- Form the orthogonal complement W = (ℂ ∙ e₀)ᗮ, which has dimension k.
    let L : Submodule ℂ V := Submodule.span ℂ {e₀}
    let W : Submodule ℂ V := Lᗮ
    have hL_finrank : Module.finrank ℂ L = 1 := by
      have he₀_ne : e₀ ≠ 0 := by
        intro h
        rw [h, norm_zero] at he₀_norm
        norm_num at he₀_norm
      exact finrank_span_singleton he₀_ne
    have hW_finrank : Module.finrank ℂ W = k := by
      have hsum : Module.finrank ℂ L + Module.finrank ℂ W = Module.finrank ℂ V :=
        Submodule.finrank_add_finrank_orthogonal L
      omega
    -- Compress T to W via orthogonal projection.
    let P : V →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap
    let S : W →ₗ[ℂ] W := P.comp (T.comp W.subtype)
    obtain ⟨bW, hbW⟩ := ih W hW_finrank S
    -- Assemble the orthonormal basis b : Fin (k + 1) → V with b 0 = e₀ and b (i.succ) = bW i.
    let f : Fin (k + 1) → V := Fin.cons e₀ (fun i => (bW i : V))
    have hf_ortho : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp [f, inner_self_eq_norm_sq_to_K, he₀_norm]
        | succ j' =>
          simp only [f, Fin.cons_zero, Fin.cons_succ]
          rw [if_neg (Fin.succ_ne_zero j').symm]
          have hmem : (bW j' : V) ∈ Lᗮ := (bW j').property
          exact hmem e₀ (Submodule.subset_span (Set.mem_singleton e₀))
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [f, Fin.cons_zero, Fin.cons_succ]
          rw [if_neg (Fin.succ_ne_zero i')]
          have hmem : (bW i' : V) ∈ Lᗮ := (bW i').property
          have h0 : inner ℂ e₀ (bW i' : V) = 0 :=
            hmem e₀ (Submodule.subset_span (Set.mem_singleton e₀))
          rw [← inner_conj_symm, h0, map_zero]
        | succ j' =>
          simp only [f, Fin.cons_succ, Fin.succ_inj]
          have h := orthonormal_iff_ite.mp bW.orthonormal i' j'
          simpa [Submodule.coe_inner] using h
    let b : OrthonormalBasis (Fin (k + 1)) ℂ V :=
      OrthonormalBasis.mkOfOrthogonalEqBot hf_ortho (by
        rw [Submodule.eq_bot_iff]
        intro x hx
        -- Write x = α • e₀ + w with w ∈ W; orthogonality to f forces α = 0 and w = 0.
        have hx_e0 : inner ℂ e₀ x = 0 := hx e₀ (Submodule.subset_span ⟨0, by simp [f]⟩)
        have hx_W : x ∈ W := by
          intro y hy
          rw [Submodule.mem_span_singleton] at hy
          rcases hy with ⟨c, rfl⟩
          rw [inner_smul_left, hx_e0, mul_zero]
        have hx_bW : (⟨x, hx_W⟩ : W) = 0 := by
          apply bW.repr.injective
          ext i
          rw [bW.repr_apply_apply, map_zero, PiLp.zero_apply]
          have hi : inner ℂ (bW i : V) x = 0 :=
            hx (bW i : V) (Submodule.subset_span ⟨i.succ, by simp [f]⟩)
          simpa [Submodule.coe_inner] using hi
        exact congrArg Subtype.val hx_bW)
    refine ⟨b, ?_⟩
    intro i j hji
    have hb_apply : ∀ m : Fin (k + 1), b m = f m := fun m => by
      simp [b]
    have h_entry : LinearMap.toMatrix b.toBasis b.toBasis T i j = inner ℂ (b i) (T (b j)) := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
    rw [h_entry, hb_apply i, hb_apply j]
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact (lt_irrefl _ hji).elim
      | succ i' =>
        simp only [f, Fin.cons_zero, Fin.cons_succ, hTe₀, inner_smul_right]
        have hmem : (bW i' : V) ∈ Lᗮ := (bW i').property
        have h0 : inner ℂ e₀ (bW i' : V) = 0 :=
          hmem e₀ (Submodule.subset_span (Set.mem_singleton e₀))
        rw [← inner_conj_symm, h0, map_zero, mul_zero]
    | succ j' =>
      cases i using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hji).elim
      | succ i' =>
        have hji' : j' < i' := Fin.succ_lt_succ_iff.mp hji
        simp only [f, Fin.cons_succ]
        have h_proj : inner ℂ (bW i' : V) (T (bW j' : V)) = inner ℂ (bW i') (S (bW j')) := by
          change inner ℂ (bW i' : V) (T (bW j' : V)) =
            inner ℂ (bW i' : V) (W.orthogonalProjectionOnto (T (bW j' : V)) : V)
          exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (bW i') (T (bW j' : V))).symm
        rw [h_proj]
        have hS_entry : LinearMap.toMatrix bW.toBasis bW.toBasis S i' j' =
            inner ℂ (bW i') (S (bW j')) := by
          rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
        rw [← hS_entry]
        exact hbW i' j' hji'

-- Zone 5: Primary Public Theorem
/--
**Schur's Theorem** (Axler, Theorem 6.38):
Suppose `V` is a finite-dimensional complex inner product space and `T : V →ₗ[ℂ] V`
is a linear operator on `V`. Then there exists an orthonormal basis `b` of `V`
with respect to which the matrix of `T` is upper triangular.
-/
theorem schurs_theorem
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ i j : Fin (Module.finrank ℂ V), j < i →
        LinearMap.toMatrix b.toBasis b.toBasis T i j = 0 :=
  schurs_theorem_aux (Module.finrank ℂ V) V rfl T

-- Zone 6: Non-Vacuity Witness
/--
Explicit non-vacuity witness on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`):
the operator `T(z₁, z₂) = (-z₂, z₁)` has an orthonormal basis
`u₁ = (1/√2)(1, -i)`, `u₂ = (1/√2)(1, i)` with respect to which `T` is
upper triangular (in fact diagonal, with eigenvalues `i` and `-i`).
-/
theorem schurs_theorem_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (b : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
        (EuclideanSpace ℂ (Fin 2))),
      ∀ i j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))), j < i →
        LinearMap.toMatrix b.toBasis b.toBasis T i j = 0 := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 ![-z 1, z 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  obtain ⟨b, hb⟩ := schurs_theorem T
  exact ⟨T, b, hb⟩

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
