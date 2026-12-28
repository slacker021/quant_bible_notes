import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DirectSumOrthogonalComplement
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery

/-!
# Algebraic and Metric Properties of Orthogonal Projections

Formalization of:
`Proof of Algebraic and Metric Properties of Orthogonal Projections.md`
(Linear Analysis 1, Module 6 - Inner Product Spaces, Chapter 3).

Given a scalar field `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), an arbitrary (not necessarily
finite-dimensional) inner product space `V` over `𝕜`, and a finite-dimensional
subspace `U : Submodule 𝕜 V`, the direct-sum decomposition `V = U ⊕ Uᗮ` defines
the orthogonal projection `P_U : V →ₗ[𝕜] V`. We prove:
- Boundary case (`finrank 𝕜 U = 0`): `P_U = 0`.
- (a) Linearity: `P_U ∈ L(V)` (additivity and homogeneity).
- (b) Fixes `U`: `P_U u = u` for all `u ∈ U`.
- (c) Annihilates `Uᗮ`: `P_U w = 0` for all `w ∈ Uᗮ`.
- (d) Range: `range P_U = U`.
- (e) Null space: `ker P_U = Uᗮ`.
- (f) Residual: `v - P_U v ∈ Uᗮ`.
- (g) Idempotency: `P_U ∘ P_U = P_U`.
- (h) Contraction: `‖P_U v‖ ≤ ‖v‖`.
- (i) Orthonormal basis formula: `P_U v = ∑ k, ⟪e k, v⟫ • e k`.
- (j) Complementary projection (finite-dimensional `V`): `P_{Uᗮ} = id - P_U`.
- (k) Vanishing product: `P_X ∘ P_Y = 0 ↔ ∀ x ∈ X, ∀ y ∈ Y, ⟪x, y⟫ = 0`.
- (l) Riesz characterization: `P_U v` is the unique `w ∈ U` with `∀ u ∈ U, ⟪u, v⟫ = ⟪u, w⟫`.
-/

open scoped BigOperators InnerProductSpace

namespace QuantBible.LinearAnalysis1.Module6.Chapter3

section Definition

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The orthogonal projection `P_U : V →ₗ[𝕜] V` onto a finite-dimensional subspace `U`
induced by the direct-sum decomposition `V = U ⊕ Uᗮ`. -/
noncomputable def orthProj (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] : V →ₗ[𝕜] V :=
  U.subtype.comp (Submodule.projectionOnto U Uᗮ (directSum_orthogonalComplement U))

end Definition

section General

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]

/-- Characterization of `orthProj U v` via the unique decomposition `v = u + w`. -/
theorem orthProj_eq_of_add_eq {v u w : V} (hu : u ∈ U) (hw : w ∈ Uᗮ) (h : u + w = v) :
    orthProj U v = u := by
  unfold orthProj
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  have h1 : Submodule.projectionOnto U Uᗮ (directSum_orthogonalComplement U) (u + w) =
      ⟨u, hu⟩ := by
    rw [map_add]
    rw [Submodule.projectionOnto_apply_left (directSum_orthogonalComplement U) ⟨u, hu⟩]
    rw [Submodule.projectionOnto_apply_right (directSum_orthogonalComplement U) ⟨w, hw⟩]
    simp
  rw [← h, h1]

/-- Boundary case (`dim U = 0`): `P_U = 0`. -/
theorem orthProj_boundary (h0 : Module.finrank 𝕜 U = 0) :
    orthProj U = 0 := by
  obtain ⟨hU, hUperp, _⟩ := directSum_orthogonalComplement_boundary U h0
  ext v
  have hv : v ∈ Uᗮ := by simp [hUperp]
  have h0U : (0 : V) ∈ U := U.zero_mem
  exact orthProj_eq_of_add_eq U h0U hv (zero_add v)

/-- Part (a): `P_U` is a linear map (additivity and homogeneity). -/
theorem orthProj_linear :
    (∀ v₁ v₂ : V, orthProj U (v₁ + v₂) = orthProj U v₁ + orthProj U v₂) ∧
    (∀ (c : 𝕜) (v : V), orthProj U (c • v) = c • orthProj U v) :=
  ⟨fun v₁ v₂ => map_add (orthProj U) v₁ v₂, fun c v => map_smul (orthProj U) c v⟩

/-- Part (b): `P_U u = u` for every `u ∈ U`. -/
theorem orthProj_apply_mem {u : V} (hu : u ∈ U) : orthProj U u = u :=
  orthProj_eq_of_add_eq U hu Uᗮ.zero_mem (add_zero u)

/-- Part (c): `P_U w = 0` for every `w ∈ Uᗮ`. -/
theorem orthProj_apply_orthogonal {w : V} (hw : w ∈ Uᗮ) : orthProj U w = 0 :=
  orthProj_eq_of_add_eq U U.zero_mem hw (zero_add w)

/-- Every value `P_U v` lies in `U`. -/
theorem orthProj_mem (v : V) : orthProj U v ∈ U := by
  unfold orthProj
  exact (Submodule.projectionOnto U Uᗮ (directSum_orthogonalComplement U) v).property

/-- Part (d): `range P_U = U`. -/
theorem orthProj_range : LinearMap.range (orthProj U) = U := by
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact orthProj_mem U v
  · intro hx
    exact ⟨x, orthProj_apply_mem U hx⟩

/-- Part (f): `v - P_U v ∈ Uᗮ` for every `v ∈ V`. -/
theorem orthProj_sub_mem_orthogonal (v : V) : v - orthProj U v ∈ Uᗮ := by
  have hsup := directSum_orthogonalComplement_sup U
  have hv : v ∈ U ⊔ Uᗮ := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, huv⟩
  have hpu : orthProj U v = u := orthProj_eq_of_add_eq U hu hw huv
  rw [hpu, ← huv]
  simpa using hw

/-- Part (e): `ker P_U = Uᗮ`. -/
theorem orthProj_ker : LinearMap.ker (orthProj U) = Uᗮ := by
  ext v
  simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have hres := orthProj_sub_mem_orthogonal U v
    simpa [hv] using hres
  · intro hw
    exact orthProj_apply_orthogonal U hw

/-- Part (g): Idempotency `P_U ∘ P_U = P_U`. -/
theorem orthProj_idempotent : (orthProj U).comp (orthProj U) = orthProj U := by
  ext v
  simp only [LinearMap.comp_apply]
  exact orthProj_apply_mem U (orthProj_mem U v)

/-- Part (h): Contraction `‖P_U v‖ ≤ ‖v‖`. -/
theorem orthProj_norm_le (v : V) : ‖orthProj U v‖ ≤ ‖v‖ := by
  have horth : inner 𝕜 (orthProj U v) (v - orthProj U v) = 0 :=
    orthProj_sub_mem_orthogonal U v (orthProj U v) (orthProj_mem U v)
  have hpyth : ‖orthProj U v + (v - orthProj U v)‖ ^ 2 =
      ‖orthProj U v‖ ^ 2 + ‖v - orthProj U v‖ ^ 2 := by
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : orthProj U v + (v - orthProj U v) = v := by abel
  rw [hsum] at hpyth
  have hsq : ‖orthProj U v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖v - orthProj U v‖]
  nlinarith [norm_nonneg (orthProj U v), norm_nonneg v]

/-- Part (i): Orthonormal basis formula `P_U v = ∑ k, ⟪e k, v⟫ • e k`. -/
theorem orthProj_orthonormalBasis_eq
    {m : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 U) (v : V) :
    orthProj U v = ∑ k, inner 𝕜 (e k : V) v • (e k : V) := by
  have hp : orthProj U v ∈ U := orthProj_mem U v
  have hfourier : orthProj U v = ∑ k, inner 𝕜 (e k : V) (orthProj U v) • (e k : V) := by
    have h := e.sum_repr ⟨orthProj U v, hp⟩
    have hval := congrArg Subtype.val h
    simpa [OrthonormalBasis.repr_apply_apply] using hval.symm
  rw [hfourier]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hres : inner 𝕜 (e k : V) (v - orthProj U v) = 0 :=
    orthProj_sub_mem_orthogonal U v (e k : V) (e k).property
  rw [inner_sub_right] at hres
  have heq : inner 𝕜 (e k : V) (orthProj U v) = inner 𝕜 (e k : V) v :=
    (sub_eq_zero.mp hres).symm
  rw [heq]

/-- Part (j): Complementary projection `P_{Uᗮ} = id - P_U` when `V` is finite-dimensional. -/
theorem orthProj_orthogonal_eq_id_sub [FiniteDimensional 𝕜 V] :
    orthProj Uᗮ = LinearMap.id - orthProj U := by
  ext v
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  have hdd : (Uᗮ)ᗮ = U := U.orthogonal_orthogonal
  have hu : orthProj U v ∈ (Uᗮ)ᗮ := by
    rw [hdd]
    exact orthProj_mem U v
  have hw : v - orthProj U v ∈ Uᗮ := orthProj_sub_mem_orthogonal U v
  exact orthProj_eq_of_add_eq Uᗮ hw hu (by abel)

/-- Part (k): Vanishing product `P_X ∘ P_Y = 0 ↔ ∀ x ∈ X, ∀ y ∈ Y, ⟪x, y⟫ = 0`. -/
theorem orthProj_comp_eq_zero_iff
    (X Y : Submodule 𝕜 V) [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] :
    (orthProj X).comp (orthProj Y) = 0 ↔ ∀ x ∈ X, ∀ y ∈ Y, inner 𝕜 x y = 0 := by
  constructor
  · intro h x hx y hy
    have hpy : orthProj Y y = y := orthProj_apply_mem Y hy
    have hpx : orthProj X y = 0 := by
      have := congrArg (fun f : V →ₗ[𝕜] V => f y) h
      simpa [LinearMap.comp_apply, hpy] using this
    have hyX : y ∈ Xᗮ := by
      rw [← orthProj_ker X]
      exact hpx
    exact hyX x hx
  · intro h
    ext v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hy : orthProj Y v ∈ Y := orthProj_mem Y v
    have hyX : orthProj Y v ∈ Xᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      exact h x hx (orthProj Y v) hy
    exact orthProj_apply_orthogonal X hyX

/-- Part (l): Riesz representation characterization of `P_U v`. -/
theorem orthProj_riesz_unique (v : V) :
    ∃! w : U, ∀ u : U, inner 𝕜 (u : V) v = inner 𝕜 (u : V) (w : V) := by
  have hP : ∀ u : U, inner 𝕜 (u : V) v = inner 𝕜 (u : V) (orthProj U v) := by
    intro u
    have hres : inner 𝕜 (u : V) (v - orthProj U v) = 0 :=
      orthProj_sub_mem_orthogonal U v (u : V) u.property
    rw [inner_sub_right] at hres
    exact sub_eq_zero.mp hres
  refine ⟨⟨orthProj U v, orthProj_mem U v⟩, hP, ?_⟩
  intro w hw
  have hdiff_mem : (w : V) - orthProj U v ∈ U := U.sub_mem w.property (orthProj_mem U v)
  have hzero : inner 𝕜 ((w : V) - orthProj U v) ((w : V) - orthProj U v) = 0 := by
    rw [inner_sub_right, ← hw ⟨(w : V) - orthProj U v, hdiff_mem⟩,
      hP ⟨(w : V) - orthProj U v, hdiff_mem⟩, sub_self]
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))

end General

section NonVacuityWitness

/-- Explicit non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)` with
`U = X = span {e₀}` and `Y = span {e₁}`: `P_{Uᗮ} = id - P_U` and `P_X ∘ P_Y = 0`. -/
theorem orthProj_properties_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let e1 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
    let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e0}
    let Y : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e1}
    orthProj Uᗮ = LinearMap.id - orthProj U ∧
      (orthProj U).comp (orthProj Y) = 0 := by
  intro e0 e1 U Y
  refine ⟨orthProj_orthogonal_eq_id_sub U, ?_⟩
  rw [orthProj_comp_eq_zero_iff]
  intro x hx y hy
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
  rw [inner_smul_left, inner_smul_right]
  have he : inner 𝕜 e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  simp [he]

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module6.Chapter3
