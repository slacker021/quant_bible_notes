-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Proposition 1 & Proposition 2: Factorization Criteria via Null-Space and Range Inclusions
# Markdown Proof: [[Proof of Factorization Criteria via Null-Space and Range Inclusions]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercises 3.B.30–31
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Assume `W` is finite-dimensional. For linear maps `S, T : V →ₗ[𝔽] W`,
`ker S ⊆ ker T` if and only if there exists `E : W →ₗ[𝔽] W` such that `T = E ∘ S`.
-/
theorem factorization_via_null_space_inclusion
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W]
    (S T : V →ₗ[𝔽] W) :
    LinearMap.ker S ≤ LinearMap.ker T ↔ ∃ E : W →ₗ[𝔽] W, T = E.comp S := by
  constructor
  · -- Forward direction: ker S ≤ ker T implies ∃ E, T = E.comp S.
    intro h_ker
    classical
    let R : Submodule 𝔽 W := LinearMap.range S
    -- Milestone 1: Well-definedness of T on preimages of elements in range S.
    have h_well_def : ∀ {v₁ v₂ : V}, S v₁ = S v₂ → T v₁ = T v₂ := by
      intro v₁ v₂ h_eq
      have h_sub_ker : v₁ - v₂ ∈ LinearMap.ker S := by
        change S (v₁ - v₂) = 0
        rw [map_sub, h_eq, sub_self]
      have h_sub_T : T (v₁ - v₂) = 0 := h_ker h_sub_ker
      rw [map_sub, sub_eq_zero] at h_sub_T
      exact h_sub_T
    -- Milestone 2: Define the induced linear map f : range S →ₗ[𝔽] W.
    let f : R →ₗ[𝔽] W :=
      { toFun := fun w => T (Classical.choose w.property)
        map_add' := fun w₁ w₂ => by
          have h_pre : S (Classical.choose (w₁ + w₂).property) =
              S (Classical.choose w₁.property + Classical.choose w₂.property) := by
            rw [Classical.choose_spec (w₁ + w₂).property, map_add,
                Classical.choose_spec w₁.property, Classical.choose_spec w₂.property]
            rfl
          rw [h_well_def h_pre, map_add]
        map_smul' := fun c w => by
          have h_pre : S (Classical.choose (c • w).property) =
              S (c • Classical.choose w.property) := by
            rw [Classical.choose_spec (c • w).property, map_smul, Classical.choose_spec w.property]
            rfl
          rw [h_well_def h_pre, map_smul]
          rfl }
    -- Milestone 3: Extend f from range S to all of W via a complementary subspace.
    obtain ⟨C, h_compl⟩ := Submodule.exists_isCompl R
    let p : W →ₗ[𝔽] R := R.projectionOnto C h_compl
    let E : W →ₗ[𝔽] W := f.comp p
    refine ⟨E, ?_⟩
    ext v
    have h_sv_mem : S v ∈ R := ⟨v, rfl⟩
    have h_proj : p (S v) = ⟨S v, h_sv_mem⟩ :=
      Submodule.projectionOnto_apply_left h_compl ⟨S v, h_sv_mem⟩
    have h_pre : S (Classical.choose h_sv_mem) = S v :=
      Classical.choose_spec h_sv_mem
    calc
      T v = T (Classical.choose h_sv_mem) := (h_well_def h_pre).symm
      _ = f ⟨S v, h_sv_mem⟩ := rfl
      _ = f (p (S v)) := by rw [h_proj]
      _ = E.comp S v := rfl
  · -- Converse direction: T = E.comp S implies ker S ≤ ker T.
    rintro ⟨E, h_eq⟩ v hv
    change T v = 0
    have h_sv_zero : S v = 0 := hv
    calc
      T v = (E.comp S) v := by rw [h_eq]
      _ = E (S v) := rfl
      _ = E 0 := by rw [h_sv_zero]
      _ = 0 := map_zero E

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 1)
/--
Certifies that the hypotheses of `factorization_via_null_space_inclusion` are jointly satisfiable
by the explicit non-degenerate linear maps `S(x₁, x₂) = (x₁, 0)` and `T(x₁, x₂) = (2 x₁, 0)`
on `ℝ × ℝ`.
-/
lemma factorization_via_null_space_inclusion_witness :
    ∃ (S T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      LinearMap.ker S ≤ LinearMap.ker T ∧
      (∃ E : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), T = E.comp S) ∧
      S ≠ 0 ∧ T ≠ 0 ∧ Nontrivial (ℝ × ℝ) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, 0)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1, 0)
      map_add' := fun p q => by ext <;> simp [mul_add]
      map_smul' := fun c p => by ext <;> simp [mul_left_comm] }
  let E : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (2 : ℝ) • LinearMap.id
  have h_fact : T = E.comp S := by
    ext p <;> simp [T, E, S]
  have h_ker : LinearMap.ker S ≤ LinearMap.ker T :=
    (factorization_via_null_space_inclusion S T).mpr ⟨E, h_fact⟩
  have h_S_ne : S ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => (f (1, 0)).1) h
    simp [S] at h1
  have h_T_ne : T ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => (f (1, 0)).1) h
    simp [T] at h1
  exact ⟨S, T, h_ker, ⟨E, h_fact⟩, h_S_ne, h_T_ne, inferInstance⟩

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Assume `V` is finite-dimensional. For linear maps `S, T : V →ₗ[𝔽] W`,
`range S ⊆ range T` if and only if there exists `E : V →ₗ[𝔽] V` such that `S = T ∘ E`.
-/
theorem factorization_via_range_inclusion
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] W) :
    LinearMap.range S ≤ LinearMap.range T ↔ ∃ E : V →ₗ[𝔽] V, S = T.comp E := by
  constructor
  · -- Forward direction: range S ≤ range T implies ∃ E, S = T.comp E.
    intro h_range
    classical
    let b := Module.Basis.ofVectorSpace 𝔽 V
    -- For each basis vector b i, S (b i) ∈ range S ≤ range T, so pick u i with T (u i) = S (b i).
    have h_exists : ∀ i, ∃ u : V, T u = S (b i) := fun i =>
      h_range ⟨b i, rfl⟩
    let u := fun i => Classical.choose (h_exists i)
    have h_u : ∀ i, T (u i) = S (b i) := fun i =>
      Classical.choose_spec (h_exists i)
    let E : V →ₗ[𝔽] V := b.constr 𝔽 u
    refine ⟨E, ?_⟩
    apply b.ext
    intro i
    calc
      S (b i) = T (u i) := (h_u i).symm
      _ = T (E (b i)) := by rw [Module.Basis.constr_basis]
      _ = (T.comp E) (b i) := rfl
  · -- Converse direction: S = T.comp E implies range S ≤ range T.
    rintro ⟨E, h_eq⟩ w ⟨v, rfl⟩
    exact ⟨E v, by rw [h_eq]; rfl⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma (Proposition 2)
/--
Certifies that the hypotheses of `factorization_via_range_inclusion` are jointly satisfiable
by the explicit non-degenerate linear maps `S(x₁, x₂) = (x₁, 0)` and `T(x₁, x₂) = (2 x₁, 0)`
on `ℝ × ℝ`.
-/
lemma factorization_via_range_inclusion_witness :
    ∃ (S T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      LinearMap.range S ≤ LinearMap.range T ∧
      (∃ E : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ), S = T.comp E) ∧
      S ≠ 0 ∧ T ≠ 0 ∧ Nontrivial (ℝ × ℝ) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1, 0)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (2 * p.1, 0)
      map_add' := fun p q => by ext <;> simp [mul_add]
      map_smul' := fun c p => by ext <;> simp [mul_left_comm] }
  let E : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := ((2 : ℝ)⁻¹) • LinearMap.id
  have h_fact : S = T.comp E := by
    ext p <;> simp [T, E, S]
  have h_range : LinearMap.range S ≤ LinearMap.range T :=
    (factorization_via_range_inclusion S T).mpr ⟨E, h_fact⟩
  have h_S_ne : S ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => (f (1, 0)).1) h
    simp [S] at h1
  have h_T_ne : T ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => (f (1, 0)).1) h
    simp [T] at h1
  exact ⟨S, T, h_range, ⟨E, h_fact⟩, h_S_ne, h_T_ne, inferInstance⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.factorization_via_null_space_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_via_null_space_inclusion

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.factorization_via_null_space_inclusion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_via_null_space_inclusion_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.factorization_via_range_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_via_range_inclusion

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.factorization_via_range_inclusion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factorization_via_range_inclusion_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
