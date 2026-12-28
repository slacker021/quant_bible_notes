import Mathlib

/-!
# Double Orthogonal Complement Recovery

Formalization of the proof in:
`src/Mathematics/Linear Analysis 1/Module 6 - Inner Product Spaces/Proofs and Derivations/`
`Chapter 3/Proof of Double Orthogonal Complement Recovery.md`

Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `V` an arbitrary (not necessarily finite-dimensional)
inner product space over `𝕜`, and `U` a finite-dimensional subspace of `V`. Then:
`Uᗮᗮ = U`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery

section Main

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **Boundary Case (`U = ⊥`)**: The double orthogonal complement of the zero subspace is
the zero subspace, since `⊥ᗮ = ⊤` and `⊤ᗮ = ⊥`. -/
theorem doubleOrthogonal_bot : (⊥ : Submodule 𝕜 V)ᗮᗮ = ⊥ := by
  rw [Submodule.bot_orthogonal_eq_top, Submodule.top_orthogonal_eq_bot]

/-- **Forward Inclusion (`U ≤ Uᗮᗮ`)**: Every subspace is contained in its double orthogonal
complement. This does not require `U` to be finite-dimensional. -/
theorem le_doubleOrthogonal (U : Submodule 𝕜 V) : U ≤ Uᗮᗮ := by
  intro u hu w hw
  have huw : inner 𝕜 u w = 0 := hw u hu
  rw [inner_eq_zero_symm]
  exact huw

/-- **Reverse Inclusion (`Uᗮᗮ ≤ U`)**: For any finite-dimensional subspace `U` of an arbitrary
inner product space `V`, we have `Uᗮᗮ ≤ U`. -/
theorem doubleOrthogonal_le (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] : Uᗮᗮ ≤ U := by
  intro v hv
  have hmem_sup : v ∈ U ⊔ Uᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
    trivial
  rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, w, hw, huv⟩
  have hsub_orth : v - u ∈ Uᗮ := by
    have : v - u = w := by rw [← huv]; abel
    rw [this]
    exact hw
  have hsub_double : v - u ∈ Uᗮᗮ :=
    Uᗮᗮ.sub_mem hv (le_doubleOrthogonal U hu)
  have hzero : v - u = 0 := by
    have hself : inner 𝕜 (v - u) (v - u) = 0 := hsub_double (v - u) hsub_orth
    exact inner_self_eq_zero.mp hself
  have hvu : v = u := sub_eq_zero.mp hzero
  rw [hvu]
  exact hu

/-- **Main Theorem (Double Orthogonal Complement Recovery)**: For any finite-dimensional
subspace `U` of an arbitrary (not necessarily finite-dimensional) inner product space `V`
over `ℝ` or `ℂ`, `Uᗮᗮ = U`. -/
theorem double_orthogonal_complement_recovery (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] :
    Uᗮᗮ = U :=
  le_antisymm (doubleOrthogonal_le U) (le_doubleOrthogonal U)

end Main

section NonVacuity

/-- Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the one-dimensional
subspace spanned by `e₀`: `U` is a proper nontrivial finite-dimensional subspace and
satisfies `Uᗮᗮ = U`. -/
theorem non_vacuity_witness :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ Uᗮᗮ = U := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  refine ⟨U, ?_, ?_, double_orthogonal_complement_recovery U⟩
  · intro hbot
    have he0 : e0 ∈ U := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at he0
    have h0 : e0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x => x 0) he0
    simp [e0] at h0
  · intro htop
    have he1 : e1 ∈ U := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
    have h1 : (c • e0) 1 = e1 1 := congrArg (fun x => x 1) hc
    simp [e0, e1] at h1

end NonVacuity

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.DoubleOrthogonalComplementRecovery
