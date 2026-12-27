-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projection

/-!
# Volume: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Proposition: Proof of Complementary-Subspace Restriction onto the Range
# Markdown Proof: [[Proof of Complementary-Subspace Restriction onto the Range]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to any field `𝔽` with `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any linear map `T : V →ₗ[𝔽] W` on a finite-dimensional
vector space `V`, there exists a subspace `U` of `V` whose intersection with
`LinearMap.ker T` is trivial and whose image under `T` equals `LinearMap.range T`.
-/
theorem complementary_subspace_restriction_onto_range
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    ∃ U : Submodule 𝔽 V,
      U ⊓ LinearMap.ker T = ⊥ ∧
      (T '' (U : Set V)) = (LinearMap.range T : Set W) := by
  -- Milestone 1: Obtain a complementary subspace `U` to `ker T` in `V`.
  obtain ⟨U, h_compl⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  -- Milestone 2: Extract the sum and trivial-intersection properties.
  have h_sup : LinearMap.ker T ⊔ U = ⊤ := h_compl.sup_eq_top
  have h_inf : U ⊓ LinearMap.ker T = ⊥ := h_compl.symm.inf_eq_bot
  -- Milestone 3: Prove `{T u : u ∈ U} = range T` by double inclusion.
  have h_range : (T '' (U : Set V)) = (LinearMap.range T : Set W) := by
    apply Set.Subset.antisymm
    · intro w hw
      rcases hw with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    · intro w hw
      rcases hw with ⟨v, rfl⟩
      have hv_sup : v ∈ LinearMap.ker T ⊔ U := by
        rw [h_sup]
        trivial
      rcases Submodule.mem_sup.mp hv_sup with ⟨x, hx, u, hu, h_sum⟩
      refine ⟨u, hu, ?_⟩
      have h_Tx : T x = 0 := hx
      calc
        T u = 0 + T u := (zero_add (T u)).symm
        _ = T x + T u := by rw [h_Tx]
        _ = T (x + u) := (T.map_add x u).symm
        _ = T v := by rw [h_sum]
  exact ⟨U, h_inf, h_range⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `complementary_subspace_restriction_onto_range`
are jointly satisfiable by the first-coordinate projection `T(x₁, x₂) = x₁` from
`ℝ²` to `ℝ` with complementary subspace `U = {(x₁, 0) : x₁ ∈ ℝ}`.
-/
lemma complementary_subspace_restriction_onto_range_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (U : Submodule ℝ (Fin 2 → ℝ)),
      U ⊓ LinearMap.ker T = ⊥ ∧
      (T '' (U : Set (Fin 2 → ℝ))) = (LinearMap.range T : Set ℝ) ∧
      (LinearMap.ker T ≠ ⊥) ∧
      (LinearMap.range T ≠ ⊥) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let U : Submodule ℝ (Fin 2 → ℝ) :=
    { carrier := {v : Fin 2 → ℝ | v 1 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a 1 + b 1 = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change c * a 1 = 0
        rw [ha, mul_zero] }
  refine ⟨T, U, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro v hv
    have hvU : v 1 = 0 := hv.1
    have hvK : v 0 = 0 := hv.2
    funext i
    fin_cases i
    · exact hvK
    · exact hvU
  · apply Set.Subset.antisymm
    · intro w hw
      rcases hw with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    · intro w _
      refine ⟨fun i => if i = 0 then w else 0, ?_, ?_⟩
      · change (if (1 : Fin 2) = 0 then w else 0) = 0
        rfl
      · change (if (0 : Fin 2) = 0 then w else 0) = w
        rfl
  · intro h_bot
    let e2 : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    have h_mem : e2 ∈ LinearMap.ker T := rfl
    rw [h_bot] at h_mem
    have h_eq : e2 1 = 0 := congrFun h_mem 1
    norm_num [e2] at h_eq
  · intro h_bot
    have h_mem : (1 : ℝ) ∈ LinearMap.range T := ⟨fun _ => 1, rfl⟩
    rw [h_bot] at h_mem
    norm_num at h_mem

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.complementary_subspace_restriction_onto_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementary_subspace_restriction_onto_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.complementary_subspace_restriction_onto_range_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementary_subspace_restriction_onto_range_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
