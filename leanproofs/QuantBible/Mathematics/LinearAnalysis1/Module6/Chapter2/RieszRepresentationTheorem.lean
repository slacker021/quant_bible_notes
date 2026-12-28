-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.ExistenceOfOrthonormalBasis
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FourierExpansionAndParseval

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Theorem: Riesz Representation Theorem
# Markdown Proof: [[Proof of the Riesz Representation Theorem]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.42
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]` captures
  a finite-dimensional inner product space over `𝔽` with induced norm. Note that Mathlib's
  `inner 𝕜 x y` is conjugate-linear in the first slot and linear in the second slot (the
  opposite of Axler's convention), so Axler's `φ(u) = ⟨u, v⟩` is written `φ u = inner 𝕜 v u`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped BigOperators InnerProductSpace

-- Zone 5: Primary Target Theorems

/--
Boundary case (`dim V = 0`): when `Module.finrank 𝕜 V = 0`, `v = 0` is the unique vector
in `V` satisfying `φ u = ⟪v, u⟫_𝕜` for all `u : V`.
-/
lemma riesz_representation_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (hdim : Module.finrank 𝕜 V = 0)
    (φ : V →ₗ[𝕜] 𝕜) :
    ∃! v : V, ∀ u : V, φ u = inner 𝕜 v u := by
  haveI : Subsingleton V := Module.finrank_zero_iff.mp hdim
  refine ⟨0, fun u => ?_, fun v _ => Subsingleton.elim v 0⟩
  have hu : u = 0 := Subsingleton.elim u 0
  simp [hu]

/--
Riesz Representation Theorem (finite-dimensional): for every linear functional
`φ : V →ₗ[𝕜] 𝕜` on a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`,
there exists a unique vector `v : V` such that `φ u = ⟪v, u⟫_𝕜` for all `u : V`.
-/
theorem riesz_representation_theorem
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (φ : V →ₗ[𝕜] 𝕜) :
    ∃! v : V, ∀ u : V, φ u = inner 𝕜 v u := by
  by_cases hdim : Module.finrank 𝕜 V = 0
  · exact riesz_representation_zero hdim φ
  · obtain ⟨e⟩ := exists_orthonormal_basis (𝕜 := 𝕜) (V := V)
    let v : V := ∑ k : Fin (Module.finrank 𝕜 V), starRingEnd 𝕜 (φ (e k)) • e k
    refine ⟨v, ?_, ?_⟩
    · intro u
      have hphi : φ u = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) u * φ (e k) := by
        calc
          φ u = φ (∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) u • e k) := by
            rw [← fourier_expansion e u]
          _ = ∑ k : Fin (Module.finrank 𝕜 V), φ (inner 𝕜 (e k) u • e k) := by
            rw [map_sum]
          _ = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) u * φ (e k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [map_smul]
      have hinner : inner 𝕜 v u = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) u * φ (e k) := by
        calc
          inner 𝕜 v u
              = inner 𝕜 (∑ k : Fin (Module.finrank 𝕜 V), starRingEnd 𝕜 (φ (e k)) • e k) u := rfl
          _ = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (starRingEnd 𝕜 (φ (e k)) • e k) u := by
            rw [sum_inner]
          _ = ∑ k : Fin (Module.finrank 𝕜 V),
                starRingEnd 𝕜 (starRingEnd 𝕜 (φ (e k))) * inner 𝕜 (e k) u := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_smul_left]
          _ = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) u * φ (e k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [starRingEnd_self_apply, mul_comm]
      rw [hphi, hinner]
    · intro v' hv'
      have hsub : inner 𝕜 (v' - v) (v' - v) = 0 := by
        rw [inner_sub_left]
        have h1 : inner 𝕜 v' (v' - v) = φ (v' - v) := (hv' (v' - v)).symm
        have h2 : inner 𝕜 v (v' - v) = φ (v' - v) := by
          calc
            inner 𝕜 v (v' - v)
                = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) (v' - v) * φ (e k) := by
                  calc
                    inner 𝕜 v (v' - v)
                        = ∑ k : Fin (Module.finrank 𝕜 V),
                            inner 𝕜 (starRingEnd 𝕜 (φ (e k)) • e k) (v' - v) := by
                          rw [sum_inner]
                    _ = ∑ k : Fin (Module.finrank 𝕜 V),
                          starRingEnd 𝕜 (starRingEnd 𝕜 (φ (e k))) * inner 𝕜 (e k) (v' - v) := by
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [inner_smul_left]
                    _ = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) (v' - v) * φ (e k) := by
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [starRingEnd_self_apply, mul_comm]
            _ = φ (v' - v) := by
                  symm
                  calc
                    φ (v' - v)
                        = φ (∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) (v' - v) • e k) := by
                          rw [← fourier_expansion e (v' - v)]
                    _ = ∑ k : Fin (Module.finrank 𝕜 V), φ (inner 𝕜 (e k) (v' - v) • e k) := by
                          rw [map_sum]
                    _ = ∑ k : Fin (Module.finrank 𝕜 V), inner 𝕜 (e k) (v' - v) * φ (e k) := by
                          refine Finset.sum_congr rfl fun k _ => ?_
                          simp [map_smul]
        rw [h1, h2, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `riesz_representation_theorem` are jointly satisfiable
in `EuclideanSpace 𝕜 (Fin 3)` with `φ(z₁, z₂, z₃) = 2z₁ - 5z₂ + z₃` and unique representing
vector `v = (2, -5, 1)` for any `𝕜 ∈ {ℝ, ℂ}`.
-/
lemma riesz_representation_theorem_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (φ : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] 𝕜)
      (v : EuclideanSpace 𝕜 (Fin 3)),
      v ≠ 0 ∧
      (∀ u : EuclideanSpace 𝕜 (Fin 3), φ u = inner 𝕜 v u) ∧
      (∀ w : EuclideanSpace 𝕜 (Fin 3), (∀ u, φ u = inner 𝕜 w u) → w = v) := by
  let v : EuclideanSpace 𝕜 (Fin 3) :=
    WithLp.equiv 2 (Fin 3 → 𝕜) |>.symm ![2, -5, 1]
  let φ : EuclideanSpace 𝕜 (Fin 3) →ₗ[𝕜] 𝕜 :=
    { toFun := fun z => inner 𝕜 v z
      map_add' := fun x y => inner_add_right v x y
      map_smul' := fun c x => by
        simpa using inner_smul_right v x c }
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congr_fun (congr_arg (WithLp.equiv 2 (Fin 3 → 𝕜)) hv0) 0
    norm_num [v] at h0
  refine ⟨φ, v, hv_ne, fun _ => rfl, ?_⟩
  intro w hw
  have hsub : inner 𝕜 (w - v) (w - v) = 0 := by
    rw [inner_sub_left, ← hw (w - v)]
    change inner 𝕜 v (w - v) - inner 𝕜 v (w - v) = 0
    exact sub_self _
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.riesz_representation_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riesz_representation_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.riesz_representation_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riesz_representation_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
