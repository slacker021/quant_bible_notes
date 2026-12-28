-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EquivalentConditionsForEigenvalues

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 1 — Invariant Subspaces
# Target: Proposition: Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators
# Markdown Proof:
  [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, §5.19–5.20 / Def. 5.19
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  and `[FiniteDimensional 𝔽 V]` (for Part 3).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 5: Primary Target Theorems (Parts 1, 2, and 3)
/--
Part 1 (Well-Definedness of `T/U`):
If `U` is a `T`-invariant subspace of `V`, then `v₁ + U = v₂ + U` implies
`T v₁ + U = T v₂ + U`, so the coset `T v + U` is independent of the representative `v`.
-/
theorem quotient_operator_well_defined
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (hU : ∀ u ∈ U, T u ∈ U)
    {v₁ v₂ : V}
    (h_eq : U.mkQ v₁ = U.mkQ v₂) :
    U.mkQ (T v₁) = U.mkQ (T v₂) := by
  have h_sub : v₁ - v₂ ∈ U := (Submodule.Quotient.eq U).mp h_eq
  have h_Tsub : T (v₁ - v₂) ∈ U := hU (v₁ - v₂) h_sub
  rw [map_sub] at h_Tsub
  exact (Submodule.Quotient.eq U).mpr h_Tsub

/--
Part 2 (Linearity and Intertwining Identity):
If `U` is a `T`-invariant subspace of `V`, then there exists a linear operator
`Q : (V ⧸ U) →ₗ[𝔽] (V ⧸ U)` satisfying `Q (U.mkQ v) = U.mkQ (T v)` for all `v : V`
and the intertwining identity `Q ∘ₗ U.mkQ = U.mkQ ∘ₗ T`.
-/
theorem quotient_operator_linear_and_intertwining
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (hU : ∀ u ∈ U, T u ∈ U) :
    ∃ Q : (V ⧸ U) →ₗ[𝔽] (V ⧸ U),
      (∀ v : V, Q (U.mkQ v) = U.mkQ (T v)) ∧
      Q.comp U.mkQ = U.mkQ.comp T := by
  let Q : (V ⧸ U) →ₗ[𝔽] (V ⧸ U) :=
    U.mapQ U T (fun u hu => hU u hu)
  refine ⟨Q, ?_, ?_⟩
  · intro v
    exact Submodule.mapQ_apply U U T v
  · ext v
    rfl

/--
Part 3 (Spectral Inclusion in Finite Dimensions):
When `V` is finite-dimensional and `Q : (V ⧸ U) →ₗ[𝔽] (V ⧸ U)` is the quotient operator
satisfying `Q (U.mkQ v) = U.mkQ (T v)` for all `v : V`, every eigenvalue of `Q` is an
eigenvalue of `T`: `σ(T/U) ⊆ σ(T)`.
-/
theorem quotient_operator_spectral_inclusion
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (Q : (V ⧸ U) →ₗ[𝔽] (V ⧸ U))
    (hQ : ∀ v : V, Q (U.mkQ v) = U.mkQ (T v))
    (lam : 𝔽)
    (h_eig_Q : ∃ q : V ⧸ U, q ≠ 0 ∧ Q q = lam • q) :
    ∃ v : V, v ≠ 0 ∧ T v = lam • v := by
  have hQ_equiv := equivalent_conditions_for_eigenvalues Q lam
  have hQ_not_surj :
      ¬ Function.Surjective (Q - lam • (LinearMap.id : (V ⧸ U) →ₗ[𝔽] (V ⧸ U))) :=
    hQ_equiv.2.1.mp (hQ_equiv.1.mp h_eig_Q)
  by_contra h_not_eig_T
  have hT_equiv := equivalent_conditions_for_eigenvalues T lam
  have hT_surj :
      Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) := by
    by_contra hT_not_surj
    exact h_not_eig_T (hT_equiv.1.mpr (hT_equiv.2.1.mpr hT_not_surj))
  apply hQ_not_surj
  intro q
  rcases Submodule.Quotient.mk_surjective U q with ⟨w, rfl⟩
  rcases hT_surj w with ⟨v, hv⟩
  refine ⟨U.mkQ v, ?_⟩
  change (Q - lam • (LinearMap.id : (V ⧸ U) →ₗ[𝔽] (V ⧸ U))) (U.mkQ v) = U.mkQ w
  calc
    (Q - lam • (LinearMap.id : (V ⧸ U) →ₗ[𝔽] (V ⧸ U))) (U.mkQ v)
        = Q (U.mkQ v) - lam • U.mkQ v := by
          simp [LinearMap.sub_apply, LinearMap.smul_apply]
    _ = U.mkQ (T v) - U.mkQ (lam • v) := by
          rw [hQ v, map_smul]
    _ = U.mkQ (T v - lam • v) := by
          rw [← map_sub]
    _ = U.mkQ ((T - lam • (LinearMap.id : V →ₗ[𝔽] V)) v) := by
          simp [LinearMap.sub_apply, LinearMap.smul_apply]
    _ = U.mkQ w := by
          rw [hv]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of all three parts are simultaneously realized on `ℝ × ℝ`
with `T(x₁, x₂) = (x₁ + x₂, 2 x₂)` and `U = span{(1, 0)}`, where `U` is `T`-invariant,
`Q (U.mkQ (0, 1)) = 2 • U.mkQ (0, 1)`, and `2 ∈ σ(T)`.
-/
lemma quotient_operator_witness :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      (U : Submodule ℝ (ℝ × ℝ))
      (Q : ((ℝ × ℝ) ⧸ U) →ₗ[ℝ] ((ℝ × ℝ) ⧸ U)),
      (∀ u ∈ U, T u ∈ U) ∧
      (∀ v : ℝ × ℝ, Q (U.mkQ v) = U.mkQ (T v)) ∧
      U.mkQ (0, 1) ≠ 0 ∧
      Q (U.mkQ (0, 1)) = (2 : ℝ) • U.mkQ (0, 1) ∧
      (∃ v : ℝ × ℝ, v ≠ 0 ∧ T v = (2 : ℝ) • v) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, 2 * p.2)
      map_add' := fun p q => by
        ext <;> dsimp <;> ring
      map_smul' := fun c p => by
        ext <;> dsimp <;> ring }
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1, 0) : ℝ × ℝ)}
  have hU : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    rcases hu with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext <;> dsimp [T] <;> ring
  rcases quotient_operator_linear_and_intertwining T U hU with ⟨Q, hQ, _⟩
  have hq_ne : U.mkQ (0, 1) ≠ 0 := by
    intro h0
    have h_mem : ((0, 1) : ℝ × ℝ) ∈ U := (Submodule.Quotient.mk_eq_zero U).mp h0
    rw [Submodule.mem_span_singleton] at h_mem
    rcases h_mem with ⟨c, hc⟩
    have h2 : (0 : ℝ) = 1 := by
      have := congrArg Prod.snd hc
      dsimp at this
      linarith
    norm_num at h2
  have hq_eig : Q (U.mkQ (0, 1)) = (2 : ℝ) • U.mkQ (0, 1) := by
    rw [hQ (0, 1)]
    have h_eq : T (0, 1) - (2 : ℝ) • ((0, 1) : ℝ × ℝ) ∈ U := by
      rw [Submodule.mem_span_singleton]
      refine ⟨1, ?_⟩
      ext <;> dsimp [T] <;> ring
    rw [← map_smul]
    exact (Submodule.Quotient.eq U).mpr h_eq
  have hT_eig : ∃ v : ℝ × ℝ, v ≠ 0 ∧ T v = (2 : ℝ) • v :=
    quotient_operator_spectral_inclusion T U Q hQ 2 ⟨U.mkQ (0, 1), hq_ne, hq_eig⟩
  exact ⟨T, U, Q, hU, hQ, hq_ne, hq_eig, hT_eig⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.quotient_operator_well_defined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_operator_well_defined

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.quotient_operator_linear_and_intertwining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_operator_linear_and_intertwining

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.quotient_operator_spectral_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_operator_spectral_inclusion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.quotient_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
