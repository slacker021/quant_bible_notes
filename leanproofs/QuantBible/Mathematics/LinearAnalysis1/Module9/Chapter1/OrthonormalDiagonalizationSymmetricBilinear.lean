/-
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Theorem: Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces
# Markdown Proof: [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 9, Section 9A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace ℝ V]`, `[FiniteDimensional ℝ V]`.
-/

-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open Matrix

-- Zone 5: Primary Target Theorem
/--
Every symmetric bilinear form on a nonzero finite-dimensional real inner product space
admits a diagonal matrix representation with respect to some orthonormal basis.
-/
theorem orthonormal_diagonalization_symmetric_bilinear
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (hn_dim : Module.finrank ℝ V = n) (_hn_pos : 1 ≤ n)
    (ρ : LinearMap.BilinForm ℝ V)
    (h_sym : ∀ u v : V, ρ u v = ρ v u) :
    ∃ e : OrthonormalBasis (Fin n) ℝ V,
      ∀ i j : Fin n, i ≠ j → LinearMap.BilinForm.toMatrix e.toBasis ρ i j = 0 := by
  -- Step 1: Obtain an orthonormal basis `f` of `V`.
  let f : OrthonormalBasis (Fin n) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hn_dim)
  -- Step 2: Form the matrix `B` of `ρ` with respect to `f`.
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.BilinForm.toMatrix f.toBasis ρ
  -- Step 3: Define the unique linear operator `T` with matrix `B` in basis `f`.
  let T : V →ₗ[ℝ] V := Matrix.toLin f.toBasis f.toBasis B
  -- Step 4: Verify that `inner ℝ (T u) v = ρ u v` for all `u, v ∈ V`.
  have hT_inner : ∀ u v : V, inner ℝ (T u) v = ρ u v := by
    intro u v
    have hu : u = ∑ i : Fin n, (f.repr u i) • f i := (f.sum_repr u).symm
    have hv : v = ∑ j : Fin n, (f.repr v j) • f j := (f.sum_repr v).symm
    have hT_basis : ∀ i j : Fin n, inner ℝ (T (f i)) (f j) = ρ (f i) (f j) := by
      intro i j
      have hTi : T (f i) = ∑ k : Fin n, B k i • f k := by
        have h_mat : LinearMap.toMatrix f.toBasis f.toBasis T = B := by
          simp [T]
        have := (LinearMap.toMatrix_apply f.toBasis f.toBasis T)
        calc
          T (f i) = ∑ k : Fin n, (f.toBasis.repr (T (f i)) k) • f k := (f.toBasis.sum_repr (T (f i))).symm
          _ = ∑ k : Fin n, (LinearMap.toMatrix f.toBasis f.toBasis T k i) • f k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [this, f.coe_toBasis]
          _ = ∑ k : Fin n, B k i • f k := by rw [h_mat]
      rw [hTi, sum_inner]
      simp only [real_inner_smul_left]
      have horth : ∀ k : Fin n, inner ℝ (f k) (f j) = if k = j then (1 : ℝ) else 0 := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          simp [f.orthonormal.1 k]
        · simp [hkj, f.orthonormal.2 hkj]
      simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [B]
      rw [LinearMap.BilinForm.toMatrix_apply, f.coe_toBasis]
      exact h_sym (f j) (f i)
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT_basis j i]
  -- Step 5: Deduce that `T` is self-adjoint (symmetric).
  have hT_sym : T.IsSymmetric := by
    intro u v
    calc
      inner ℝ (T u) v = ρ u v := hT_inner u v
      _ = ρ v u := h_sym u v
      _ = inner ℝ (T v) u := (hT_inner v u).symm
      _ = inner ℝ u (T v) := real_inner_comm u (T v)
  -- Step 6: Apply the Real Spectral Theorem to obtain an orthonormal eigenbasis `e`.
  let e : OrthonormalBasis (Fin n) ℝ V := hT_sym.eigenvectorBasis hn_dim
  refine ⟨e, ?_⟩
  -- Step 7: Show that the matrix of `ρ` with respect to `e` is diagonal.
  intro i j hij
  rw [LinearMap.BilinForm.toMatrix_apply, e.coe_toBasis, ← hT_inner (e i) (e j)]
  have heig : T (e i) = (hT_sym.eigenvalues hn_dim i) • e i :=
    hT_sym.apply_eigenvectorBasis hn_dim i
  rw [heig, real_inner_smul_left, e.orthonormal.2 hij, mul_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `orthonormal_diagonalization_symmetric_bilinear` are jointly
satisfiable on `ℝ²` with `ρ((x₀, x₁), (y₀, y₁)) = x₀ y₁ + x₁ y₀`, which is nonzero, symmetric,
and non-diagonal in the standard basis yet diagonalizable in an orthonormal basis.
-/
lemma orthonormal_diagonalization_symmetric_bilinear_witness :
    ∃ (ρ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)))
      (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ u v, ρ u v = ρ v u) ∧
      (∀ i j : Fin 2, i ≠ j → LinearMap.BilinForm.toMatrix e.toBasis ρ i j = 0) ∧
      ρ ≠ 0 := by
  let ρ : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.mk₂ ℝ (fun x y => x 0 * y 1 + x 1 * y 0)
      (by intro x₁ x₂ y; simp; ring)
      (by intro c x y; simp; ring)
      (by intro x y₁ y₂; simp; ring)
      (by intro c x y; simp; ring)
  have h_sym : ∀ u v, ρ u v = ρ v u := by
    intro u v
    change u 0 * v 1 + u 1 * v 0 = v 0 * u 1 + v 1 * u 0
    ring
  have hn_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simp
  obtain ⟨e, he⟩ :=
    orthonormal_diagonalization_symmetric_bilinear hn_dim (by decide : 1 ≤ 2) ρ h_sym
  have h_ne : ρ ≠ 0 := by
    intro h0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hval : ρ u v = 0 := by rw [h0]; rfl
    change u 0 * v 1 + u 1 * v 0 = 0 at hval
    simp [u, v] at hval
  exact ⟨ρ, e, h_sym, he, h_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.orthonormal_diagonalization_symmetric_bilinear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthonormal_diagonalization_symmetric_bilinear

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.orthonormal_diagonalization_symmetric_bilinear_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthonormal_diagonalization_symmetric_bilinear_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
