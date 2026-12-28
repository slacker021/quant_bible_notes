-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates
# Markdown Proof: [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.30
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an inner product space
  over `𝔽` with induced norm. Note that Mathlib's `inner 𝕜 x y` is conjugate-linear in
  the first slot and linear in the second slot (the opposite of Axler's convention), so
  the Fourier coefficient of `v` along `e k` is written `inner 𝕜 (e k) v` and the
  inner-product coordinate formula is `∑ k, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped BigOperators InnerProductSpace

-- Zone 5: Primary Target Theorems
/--
Part (a): Fourier expansion in an orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V`.
For every `v : V`, `v = ∑ k : Fin n, ⟪e k, v⟫_𝕜 • e k`.
-/
theorem fourier_expansion
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (v : V) :
    v = ∑ k : Fin n, inner 𝕜 (e k) v • e k := by
  exact (e.sum_repr' v).symm

/--
Part (b): Parseval's identity in an orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V`.
For every `v : V`, `‖v‖ ^ 2 = ∑ k : Fin n, ‖⟪e k, v⟫_𝕜‖ ^ 2`.
-/
theorem parseval_identity
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (v : V) :
    ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 := by
  have h := e.sum_sq_norm_inner_right v
  exact h.symm

/--
Part (c): Inner-product coordinate formula in an orthonormal basis
`e : OrthonormalBasis (Fin n) 𝕜 V`.
For every `u, v : V`, `⟪u, v⟫_𝕜 = ∑ k : Fin n, starRingEnd 𝕜 ⟪e k, u⟫_𝕜 * ⟪e k, v⟫_𝕜`.
-/
theorem inner_product_coordinates
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (u v : V) :
    inner 𝕜 u v = ∑ k : Fin n, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v := by
  calc
    inner 𝕜 u v
        = inner 𝕜 u (∑ k : Fin n, inner 𝕜 (e k) v • e k) := by
          rw [← fourier_expansion e v]
    _ = ∑ k : Fin n, inner 𝕜 u (inner 𝕜 (e k) v • e k) := by
          rw [inner_sum]
    _ = ∑ k : Fin n, inner 𝕜 (e k) v * inner 𝕜 u (e k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_right]
    _ = ∑ k : Fin n, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_conj_symm u (e k), mul_comm]

/--
Combined statement of Fourier expansion, Parseval's identity, and inner-product coordinates
for an orthonormal basis `e : OrthonormalBasis (Fin n) 𝕜 V`.
-/
theorem fourier_expansion_and_parseval
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (u v : V) :
    v = ∑ k : Fin n, inner 𝕜 (e k) v • e k ∧
    ‖v‖ ^ 2 = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 ∧
    inner 𝕜 u v = ∑ k : Fin n, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v :=
  ⟨fourier_expansion e v, parseval_identity e v, inner_product_coordinates e u v⟩

/--
Boundary case (`n = 0`): all three identities hold trivially when the orthonormal basis is empty.
-/
lemma fourier_expansion_and_parseval_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (e : OrthonormalBasis (Fin 0) 𝕜 V)
    (u v : V) :
    v = ∑ k : Fin 0, inner 𝕜 (e k) v • e k ∧
    ‖v‖ ^ 2 = ∑ k : Fin 0, ‖inner 𝕜 (e k) v‖ ^ 2 ∧
    inner 𝕜 u v = ∑ k : Fin 0, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v :=
  fourier_expansion_and_parseval e u v

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `fourier_expansion_and_parseval` are jointly satisfiable
in `EuclideanSpace 𝕜 (Fin 2)` with the standard orthonormal basis `EuclideanSpace.basisFun`,
`u = (1, 1)`, and `v = (1, 0)` for any `𝕜 ∈ {ℝ, ℂ}`.
-/
lemma fourier_expansion_and_parseval_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (e : OrthonormalBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
      (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧
      v ≠ 0 ∧
      u ≠ v ∧
      v = ∑ k : Fin 2, inner 𝕜 (e k) v • e k ∧
      ‖v‖ ^ 2 = ∑ k : Fin 2, ‖inner 𝕜 (e k) v‖ ^ 2 ∧
      inner 𝕜 u v = ∑ k : Fin 2, starRingEnd 𝕜 (inner 𝕜 (e k) u) * inner 𝕜 (e k) v := by
  let e : OrthonormalBasis (Fin 2) 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) 𝕜
  let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [u] at h0
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [v] at h0
  have huv : u ≠ v := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 1) h
    simp [u, v] at h1
  have h_res := fourier_expansion_and_parseval e u v
  exact ⟨e, u, v, hu, hv, huv, h_res.1, h_res.2.1, h_res.2.2⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.fourier_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_expansion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.parseval_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parseval_identity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.inner_product_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_product_coordinates

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.fourier_expansion_and_parseval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_expansion_and_parseval

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.fourier_expansion_and_parseval_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_expansion_and_parseval_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.fourier_expansion_and_parseval_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_expansion_and_parseval_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
