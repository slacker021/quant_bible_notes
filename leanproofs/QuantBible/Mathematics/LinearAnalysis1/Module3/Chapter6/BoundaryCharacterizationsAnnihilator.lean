-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Boundary Characterizations of the Annihilator
# Markdown Proof: [[Proof of Boundary Characterizations of the Annihilator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`. We work with `Submodule.dualAnnihilator U` over a general field `𝔽`
  (covering both `ℝ` and `ℂ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 4: Private Algebraic Helper Lemmas
/--
For a finite-dimensional vector space `X` over a field `𝔽`, a submodule `S : Submodule 𝔽 X`
is the zero submodule `⊥` if and only if its finite dimension `Module.finrank 𝔽 S` is `0`.
-/
private lemma submodule_eq_bot_iff_finrank_eq_zero
    {𝔽 : Type*} [Field 𝔽]
    {X : Type*} [AddCommGroup X] [Module 𝔽 X] [FiniteDimensional 𝔽 X]
    (S : Submodule 𝔽 X) :
    S = ⊥ ↔ Module.finrank 𝔽 S = 0 := by
  exact Submodule.finrank_eq_zero.symm

/--
For a finite-dimensional vector space `X` over a field `𝔽`, a submodule `S : Submodule 𝔽 X`
equals the full ambient space `⊤` if and only if `Module.finrank 𝔽 S = Module.finrank 𝔽 X`.
-/
private lemma submodule_eq_top_iff_finrank_eq
    {𝔽 : Type*} [Field 𝔽]
    {X : Type*} [AddCommGroup X] [Module 𝔽 X] [FiniteDimensional 𝔽 X]
    (S : Submodule 𝔽 X) :
    S = ⊤ ↔ Module.finrank 𝔽 S = Module.finrank 𝔽 X := by
  constructor
  · intro h_top
    rw [h_top, finrank_top]
  · intro h_eq
    exact Submodule.eq_top_of_finrank_eq h_eq

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Boundary characterization (a) of the annihilator: for a subspace `U` of a finite-dimensional
vector space `V` over a field `𝔽`, the dual annihilator `U.dualAnnihilator` is `{0}` (`⊥`)
if and only if `U = V` (`⊤`).
-/
theorem dual_annihilator_eq_bot_iff_eq_top
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (U : Submodule 𝔽 V) :
    U.dualAnnihilator = ⊥ ↔ U = ⊤ := by
  -- Milestone 1: Dimension of `U` plus dimension of the annihilator equals `dim V`.
  have h_sum :
      Module.finrank 𝔽 U + Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 V := by
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq U
  -- Milestone 2: Chain the equivalences via finrank.
  calc
    U.dualAnnihilator = ⊥
        ↔ Module.finrank 𝔽 U.dualAnnihilator = 0 :=
          submodule_eq_bot_iff_finrank_eq_zero U.dualAnnihilator
    _ ↔ Module.finrank 𝔽 U = Module.finrank 𝔽 V := by
          omega
    _ ↔ U = ⊤ :=
          (submodule_eq_top_iff_finrank_eq U).symm

/--
Boundary characterization (b) of the annihilator: for a subspace `U` of a finite-dimensional
vector space `V` over a field `𝔽`, the dual annihilator `U.dualAnnihilator` equals the entire
dual space `V'` (`⊤`) if and only if `U = {0}` (`⊥`).
-/
theorem dual_annihilator_eq_top_iff_eq_bot
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (U : Submodule 𝔽 V) :
    U.dualAnnihilator = ⊤ ↔ U = ⊥ := by
  -- Milestone 1: `dim V' = dim V` for finite-dimensional `V`.
  have h_dual_dim :
      Module.finrank 𝔽 (Module.Dual 𝔽 V) = Module.finrank 𝔽 V := by
    exact Subspace.dual_finrank_eq
  -- Milestone 2: Dimension of `U` plus dimension of the annihilator equals `dim V`.
  have h_sum :
      Module.finrank 𝔽 U + Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 V := by
    exact Subspace.finrank_add_finrank_dualAnnihilator_eq U
  -- Milestone 3: Chain the equivalences via finrank.
  calc
    U.dualAnnihilator = ⊤
        ↔ Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 (Module.Dual 𝔽 V) :=
          submodule_eq_top_iff_finrank_eq U.dualAnnihilator
    _ ↔ Module.finrank 𝔽 U.dualAnnihilator = Module.finrank 𝔽 V := by
          rw [h_dual_dim]
    _ ↔ Module.finrank 𝔽 U = 0 := by
          omega
    _ ↔ U = ⊥ :=
          (submodule_eq_bot_iff_finrank_eq_zero U).symm

/--
Combined boundary characterizations of the annihilator: both equivalences
`U.dualAnnihilator = ⊥ ↔ U = ⊤` and `U.dualAnnihilator = ⊤ ↔ U = ⊥` hold simultaneously
for every subspace `U` of a finite-dimensional vector space `V` over a field `𝔽`.
-/
theorem boundary_characterizations_annihilator
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (U : Submodule 𝔽 V) :
    (U.dualAnnihilator = ⊥ ↔ U = ⊤) ∧ (U.dualAnnihilator = ⊤ ↔ U = ⊥) := by
  exact ⟨dual_annihilator_eq_bot_iff_eq_top U, dual_annihilator_eq_top_iff_eq_bot U⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ²` (`Fin 2 → ℝ`):
- `U = ⊤` gives `U.dualAnnihilator = ⊥`,
- `U = ⊥` gives `U.dualAnnihilator = ⊤`,
- `W = span {(1, 0)}` is a proper nonzero subspace with proper nonzero annihilator.
-/
lemma boundary_characterizations_annihilator_witness :
    let V := Fin 2 → ℝ
    let W : Submodule ℝ V := Submodule.span ℝ {![1, 0]}
    (⊤ : Submodule ℝ V).dualAnnihilator = ⊥ ∧
    (⊥ : Submodule ℝ V).dualAnnihilator = ⊤ ∧
    W ≠ ⊥ ∧ W ≠ ⊤ ∧
    W.dualAnnihilator ≠ ⊥ ∧ W.dualAnnihilator ≠ ⊤ := by
  dsimp only
  set W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 0]}
  have h_top : (⊤ : Submodule ℝ (Fin 2 → ℝ)).dualAnnihilator = ⊥ :=
    (dual_annihilator_eq_bot_iff_eq_top (⊤ : Submodule ℝ (Fin 2 → ℝ))).mpr rfl
  have h_bot : (⊥ : Submodule ℝ (Fin 2 → ℝ)).dualAnnihilator = ⊤ :=
    (dual_annihilator_eq_top_iff_eq_bot (⊥ : Submodule ℝ (Fin 2 → ℝ))).mpr rfl
  have h_W_ne_bot : W ≠ ⊥ := by
    intro h_eq
    have h_mem : (![1, 0] : Fin 2 → ℝ) ∈ W := Submodule.subset_span (Set.mem_singleton _)
    rw [h_eq, Submodule.mem_bot] at h_mem
    have h0 := congr_fun h_mem 0
    norm_num at h0
  have h_W_ne_top : W ≠ ⊤ := by
    intro h_eq
    have h_mem : (![0, 1] : Fin 2 → ℝ) ∈ W := by rw [h_eq]; trivial
    rw [Submodule.mem_span_singleton] at h_mem
    rcases h_mem with ⟨c, hc⟩
    have h1 := congr_fun hc 1
    norm_num at h1
  have h_W_ann_ne_bot : W.dualAnnihilator ≠ ⊥ := by
    intro h_eq
    exact h_W_ne_top ((dual_annihilator_eq_bot_iff_eq_top W).mp h_eq)
  have h_W_ann_ne_top : W.dualAnnihilator ≠ ⊤ := by
    intro h_eq
    exact h_W_ne_bot ((dual_annihilator_eq_top_iff_eq_bot W).mp h_eq)
  exact ⟨h_top, h_bot, h_W_ne_bot, h_W_ne_top, h_W_ann_ne_bot, h_W_ann_ne_top⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_annihilator_eq_bot_iff_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_annihilator_eq_bot_iff_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_annihilator_eq_top_iff_eq_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_annihilator_eq_top_iff_eq_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.boundary_characterizations_annihilator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_characterizations_annihilator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.boundary_characterizations_annihilator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_characterizations_annihilator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
