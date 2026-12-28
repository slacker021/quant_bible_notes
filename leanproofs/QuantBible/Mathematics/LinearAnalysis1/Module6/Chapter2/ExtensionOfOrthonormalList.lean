-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces - Chapter 2
# Target: Theorem: Extension of an Orthonormal List to an Orthonormal Basis
# Markdown Proof: [[Proof of Extension of an Orthonormal List to an Orthonormal Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 6 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is modeled by `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), the
  finite-dimensional inner product space is modeled by
  `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]`, and
  the orthonormal list `e_1, ..., e_m` is modeled by `e : Fin m → V` with
  `he : Orthonormal 𝕜 e`. The extended orthonormal basis of length `n = dim V` is
  modeled by `b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V` together with
  `hm : m ≤ Module.finrank 𝕜 V` and `∀ i : Fin m, b (Fin.castLE hm i) = e i`.
  Additional Lean-only technical typeclasses: None beyond the canonical `InnerProductSpace`,
  `FiniteDimensional`, and `RCLike` hierarchy.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Extension of an Orthonormal List to an Orthonormal Basis: every orthonormal list
`e : Fin m → V` in a finite-dimensional inner product space `V` over `𝕜 ∈ {ℝ, ℂ}`
has length `m ≤ Module.finrank 𝕜 V` and extends to an orthonormal basis
`b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V` with `b (Fin.castLE hm i) = e i`
for all `i : Fin m`.
-/
theorem extension_of_orthonormal_list
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {m : ℕ}
    (e : Fin m → V)
    (he : Orthonormal 𝕜 e) :
    ∃ (hm : m ≤ Module.finrank 𝕜 V)
      (b : OrthonormalBasis (Fin (Module.finrank 𝕜 V)) 𝕜 V),
      ∀ i : Fin m, b (Fin.castLE hm i) = e i := by
  have hm : m ≤ Module.finrank 𝕜 V := by
    have hcard := he.linearIndependent.fintype_card_le_finrank
    simpa [Fintype.card_fin] using hcard
  let s : Set (Fin (Module.finrank 𝕜 V)) := Set.range (Fin.castLE hm)
  let v : Fin (Module.finrank 𝕜 V) → V := fun j =>
    if hj : j.val < m then e ⟨j.val, hj⟩ else 0
  have hv_ortho : Orthonormal 𝕜 (s.domRestrict v) := by
    have hbij : Function.Bijective (fun i : Fin m => (⟨Fin.castLE hm i, ⟨i, rfl⟩⟩ : s)) := by
      refine ⟨?_, ?_⟩
      · intro i₁ i₂ h
        exact Fin.ext (by simpa [Fin.castLE] using congr_arg (fun x => x.1.val) h)
      · rintro ⟨j, ⟨i, rfl⟩⟩
        exact ⟨i, rfl⟩
    let equiv : Fin m ≃ s := Equiv.ofBijective _ hbij
    have hcomp : s.domRestrict v ∘ equiv = e := by
      funext i
      simp [Set.domRestrict, equiv, v, Fin.castLE]
    rw [orthonormal_iff_ite]
    intro x y
    obtain ⟨i, rfl⟩ := equiv.surjective x
    obtain ⟨j, rfl⟩ := equiv.surjective y
    have hx : (s.domRestrict v) (equiv i) = e i := congr_fun hcomp i
    have hy : (s.domRestrict v) (equiv j) = e j := congr_fun hcomp j
    rw [hx, hy]
    have hhe := (orthonormal_iff_ite.mp he) i j
    simpa [equiv.injective.eq_iff] using hhe
  obtain ⟨b, hb⟩ :=
    hv_ortho.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin (Module.finrank 𝕜 V)).symm
  refine ⟨hm, b, ?_⟩
  intro i
  have hi : Fin.castLE hm i ∈ s := ⟨i, rfl⟩
  have hbi : b (Fin.castLE hm i) = v (Fin.castLE hm i) := hb (Fin.castLE hm i) hi
  simpa [v, Fin.castLE, i.isLt] using hbi

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of `extension_of_orthonormal_list` are jointly satisfiable
in `EuclideanSpace ℝ (Fin 3)` by the explicit unit vector `e₀ = (1, 0, 0)`, which extends
to an orthonormal basis of `EuclideanSpace ℝ (Fin 3)`.
-/
lemma extension_of_orthonormal_list_witness :
    ∃ (e : Fin 1 → EuclideanSpace ℝ (Fin 3)),
      Orthonormal ℝ e ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      ∃ (hm : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
        (b : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (EuclideanSpace ℝ (Fin 3))),
        ∀ i : Fin 1, b (Fin.castLE hm i) = e i := by
  let e0 : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  let e : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ => e0
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp [e, e0, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exact ⟨e, he, finrank_euclideanSpace_fin, extension_of_orthonormal_list e he⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.extension_of_orthonormal_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_orthonormal_list

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.extension_of_orthonormal_list_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extension_of_orthonormal_list_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
