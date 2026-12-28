import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement

Formalization of:
`Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement.md`
(Linear Analysis 1, Module 6 - Inner Product Spaces, Chapter 3).

Given a scalar field `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), an arbitrary (not necessarily
finite-dimensional) inner product space `V` over `𝕜`, and a finite-dimensional
subspace `U : Submodule 𝕜 V`:
1. `V = U ⊔ Uᗮ` (every `v ∈ V` decomposes as `v = u + w` with `u ∈ U`, `w ∈ Uᗮ`),
2. `U ⊓ Uᗮ = ⊥`,
3. `IsCompl U Uᗮ` (i.e., `V = U ⊕ Uᗮ`),
4. Every `v ∈ V` admits a unique decomposition `v = u + w` with `u ∈ U`, `w ∈ Uᗮ`.

Note: Mathlib's `inner 𝕜 x y` is conjugate-linear in the first slot and linear
in the second slot, so the orthogonal projection of `v` onto an orthonormal basis
`e` of `U` is `∑ k, inner 𝕜 (e k : V) v • (e k : V)`.
-/

open scoped BigOperators InnerProductSpace

namespace QuantBible.LinearAnalysis1.Module6.Chapter3

section General

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]

/-- Boundary case (`dim U = 0`): `U = ⊥`, `Uᗮ = ⊤`, and `IsCompl U Uᗮ`. -/
theorem directSum_orthogonalComplement_boundary
    (h0 : Module.finrank 𝕜 U = 0) :
    U = ⊥ ∧ Uᗮ = ⊤ ∧ IsCompl U Uᗮ := by
  have hU : U = ⊥ := Submodule.finrank_eq_zero.mp h0
  have hUperp : Uᗮ = ⊤ := by
    rw [hU]
    exact Submodule.bot_orthogonal_eq_top
  refine ⟨hU, hUperp, ?_⟩
  rw [hU, Submodule.bot_orthogonal_eq_top]
  exact isCompl_bot_top

omit [FiniteDimensional 𝕜 U] in
/-- Intersection criterion: `U ⊓ Uᗮ = ⊥` for any subspace `U` of an inner product space. -/
theorem directSum_orthogonalComplement_inf : U ⊓ Uᗮ = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_orthogonal, Submodule.mem_bot]
  constructor
  · rintro ⟨hxU, hxPerp⟩
    exact inner_self_eq_zero.mp (hxPerp x hxU)
  · rintro rfl
    exact ⟨U.zero_mem, fun _ _ => inner_zero_right _⟩

/-- Spanning property: `U ⊔ Uᗮ = ⊤` for any finite-dimensional subspace `U`
of an arbitrary inner product space `V`. -/
theorem directSum_orthogonalComplement_sup : U ⊔ Uᗮ = ⊤ := by
  rw [eq_top_iff]
  intro v _
  by_cases h0 : Module.finrank 𝕜 U = 0
  · obtain ⟨_, hUperp, _⟩ := directSum_orthogonalComplement_boundary U h0
    have hv : v ∈ Uᗮ := by simp [hUperp]
    exact Submodule.mem_sup_right hv
  · -- Existence of an orthonormal basis `e` of `U`
    let e : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U :=
      stdOrthonormalBasis 𝕜 U
    -- Define `u = ∑ k, ⟪e k, v⟫ e k` and `w = v - u`
    let u : V := ∑ k, inner 𝕜 (e k : V) v • (e k : V)
    let w : V := v - u
    -- `u ∈ U`
    have hu : u ∈ U := by
      apply Submodule.sum_mem
      intro k _
      exact U.smul_mem _ (e k).property
    -- `w ∈ Uᗮ`: first check orthogonality against each basis vector `e j`
    have hw_basis : ∀ j, inner 𝕜 (e j : V) w = 0 := by
      intro j
      change inner 𝕜 (e j : V) (v - ∑ k, inner 𝕜 (e k : V) v • (e k : V)) = 0
      rw [inner_sub_right, inner_sum]
      have hterm : ∀ k,
          inner 𝕜 (e j : V) (inner 𝕜 (e k : V) v • (e k : V)) =
            if k = j then inner 𝕜 (e j : V) v else 0 := by
        intro k
        rw [inner_smul_right]
        have horth : inner 𝕜 (e j : V) (e k : V) = if j = k then 1 else 0 := by
          simpa using (orthonormal_iff_ite.mp e.orthonormal) j k
        rw [horth]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := Ne.symm hkj
          simp [hkj, hjk]
      simp_rw [hterm]
      simp
    have hw : w ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      let ySub : U := ⟨y, hy⟩
      have hy_repr : y = ∑ j, inner 𝕜 (e j : V) y • (e j : V) := by
        have h := e.sum_repr ySub
        have hval := congrArg Subtype.val h
        simpa [OrthonormalBasis.repr_apply_apply] using hval.symm
      rw [hy_repr, sum_inner]
      apply Finset.sum_eq_zero
      intro j _
      rw [inner_smul_left, hw_basis j, mul_zero]
    have hv : v = u + w := by simp [w]
    rw [hv]
    exact Submodule.add_mem_sup hu hw

/-- Direct-sum decomposition `V = U ⊕ Uᗮ` expressed as `IsCompl U Uᗮ`. -/
theorem directSum_orthogonalComplement : IsCompl U Uᗮ := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    exact directSum_orthogonalComplement_inf U
  · rw [codisjoint_iff]
    exact directSum_orthogonalComplement_sup U

/-- Every vector `v ∈ V` admits a unique decomposition `v = u + w` with `u ∈ U` and `w ∈ Uᗮ`. -/
theorem directSum_orthogonalComplement_existsUnique (v : V) :
    ∃! p : U × Uᗮ, (p.1 : V) + (p.2 : V) = v := by
  have hsup := directSum_orthogonalComplement_sup U
  have hv : v ∈ U ⊔ Uᗮ := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, huv⟩
  refine ⟨(⟨u, hu⟩, ⟨w, hw⟩), huv, ?_⟩
  rintro ⟨⟨u', hu'⟩, ⟨w', hw'⟩⟩ h'
  have hsub : u' - u = w - w' := by
    apply eq_of_sub_eq_zero
    calc
      (u' - u) - (w - w') = (u' + w') - (u + w) := by abel
      _ = v - v := by rw [h', huv]
      _ = 0 := sub_self v
  have hmem : u' - u ∈ U ⊓ Uᗮ := by
    refine ⟨U.sub_mem hu' hu, ?_⟩
    rw [hsub]
    exact Uᗮ.sub_mem hw hw'
  rw [directSum_orthogonalComplement_inf U, Submodule.mem_bot] at hmem
  have hu_eq : u' = u := sub_eq_zero.mp hmem
  have hw_eq : w' = w := by
    rw [hmem] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  ext <;> simp [hu_eq, hw_eq]

end General

section NonVacuityWitness

/-- Explicit non-vacuity witness on `EuclideanSpace 𝕜 (Fin 2)` with
`U = span {e₀}`: `U` is finite-dimensional and `IsCompl U Uᗮ`. -/
theorem directSum_orthogonalComplement_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    let e0 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
    let U : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := Submodule.span 𝕜 {e0}
    IsCompl U Uᗮ := by
  intro e0 U
  exact directSum_orthogonalComplement U

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module6.Chapter3
