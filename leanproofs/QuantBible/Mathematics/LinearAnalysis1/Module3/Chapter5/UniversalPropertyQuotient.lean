-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 5 - Products and Quotients of Vector Spaces
# Target: Theorem: Universal Property of Quotient Spaces
# Markdown Proof: [[Proof of Universal Property of Quotient Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Proposition 3.91 / Universal Property of Quotient Spaces (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Generalizes the scalar field `F` from `ℝ` or `ℂ` to an arbitrary
  `[Field F]` because the proof uses only field axioms. The vector spaces `V` and `W` are
  arbitrary `[AddCommGroup]` and `[Module F]` spaces (not necessarily finite-dimensional),
  `U : Submodule F V` is an arbitrary subspace, and `T : V →ₗ[F] W` is an arbitrary linear map.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- None; canonical Mathlib types `Submodule`, `V ⧸ U`, `Submodule.mkQ`, and `Submodule.liftQ`
-- are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
-- None needed; the derivation uses canonical `Submodule.Quotient` and `LinearMap` lemmas.

-- Zone 5: Primary Target Theorem
/--
Verifies the zero-subspace boundary case: when `U = ⊥`, the inclusion `⊥ ≤ ker T` always holds,
and there exists a unique linear map `S : (V ⧸ ⊥) →ₗ[F] W` satisfying `S ∘ π = T`.
-/
lemma universal_property_quotient_bot
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) :
    ∃! S : (V ⧸ (⊥ : Submodule F V)) →ₗ[F] W, S.comp (⊥ : Submodule F V).mkQ = T := by
  have h_le : (⊥ : Submodule F V) ≤ LinearMap.ker T := bot_le
  refine ⟨(⊥ : Submodule F V).liftQ T h_le, ?_, ?_⟩
  · ext v
    rfl
  · intro S' hS'
    ext v
    have h_eq := congrArg (fun f : V →ₗ[F] W => f v) hS'
    simpa using h_eq

/--
Verifies the full-space boundary case: when `U = ⊤`, a linear map `S : (V ⧸ ⊤) →ₗ[F] W`
satisfying `S ∘ π = T` exists if and only if `T = 0`.
-/
lemma universal_property_quotient_top
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) :
    (∃ S : (V ⧸ (⊤ : Submodule F V)) →ₗ[F] W, S.comp (⊤ : Submodule F V).mkQ = T) ↔ T = 0 := by
  constructor
  · rintro ⟨S, hS⟩
    ext v
    have h_zero_q : (⊤ : Submodule F V).mkQ v = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      trivial
    calc
      T v = (S.comp (⊤ : Submodule F V).mkQ) v := by rw [hS]
      _ = S ((⊤ : Submodule F V).mkQ v) := rfl
      _ = S 0 := by rw [h_zero_q]
      _ = 0 := S.map_zero
  · intro hT
    refine ⟨0, ?_⟩
    rw [hT]
    ext v
    rfl

/--
Verifies the zero-map boundary case: when `T = 0`, the zero linear map `0 : (V ⧸ U) →ₗ[F] W`
uniquely satisfies `S ∘ π = 0`.
-/
lemma universal_property_quotient_zero
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (U : Submodule F V) :
    ∃! S : (V ⧸ U) →ₗ[F] W, S.comp U.mkQ = (0 : V →ₗ[F] W) := by
  refine ⟨0, ?_, ?_⟩
  · ext v
    rfl
  · intro S' hS'
    ext v
    have h_eq := congrArg (fun f : V →ₗ[F] W => f v) hS'
    simpa using h_eq

/--
Establishes the universal property of quotient spaces: a linear map `T : V →ₗ[F] W` factors
uniquely through the quotient map `U.mkQ : V →ₗ[F] V ⧸ U` via a linear map
`S : (V ⧸ U) →ₗ[F] W` if and only if `U ≤ LinearMap.ker T`.
-/
theorem universal_property_quotient
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (U : Submodule F V)
    (T : V →ₗ[F] W) :
    (∃! S : (V ⧸ U) →ₗ[F] W, S.comp U.mkQ = T) ↔ U ≤ LinearMap.ker T := by
  constructor
  · -- Forward direction: factorization implies `U ≤ ker T`.
    rintro ⟨S, hS, _⟩ u hu
    -- Milestone 1: Elements of `U` map to zero under the quotient map `U.mkQ`.
    have h_pi_u : U.mkQ u = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hu
    -- Milestone 2: Evaluate `T = S ∘ π` at `u` and apply preservation of zero by `S`.
    change T u = 0
    calc
      T u = (S.comp U.mkQ) u := by rw [hS]
      _ = S (U.mkQ u) := rfl
      _ = S 0 := by rw [h_pi_u]
      _ = 0 := S.map_zero
  · -- Converse direction: `U ≤ ker T` implies existence and uniqueness of `S`.
    intro hU
    -- Milestone 1: Define `S` on the quotient space via `Submodule.liftQ`.
    let S : (V ⧸ U) →ₗ[F] W := U.liftQ T hU
    refine ⟨S, ?_, ?_⟩
    · -- Milestone 2: Verify the factorization `S ∘ π = T`.
      ext v
      rfl
    · -- Milestone 3: Verify uniqueness using surjectivity of the quotient map.
      intro S' hS'
      ext v
      have h_eq := congrArg (fun f : V →ₗ[F] W => f v) hS'
      calc
        S' (Submodule.Quotient.mk v) = S' (U.mkQ v) := rfl
        _ = (S'.comp U.mkQ) v := rfl
        _ = T v := h_eq
        _ = S (Submodule.Quotient.mk v) := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies the explicit non-degenerate witness `V = ℝ × ℝ`, `W = ℝ`,
`U = {(0, x₂) : x₂ ∈ ℝ}`, and `T(x₁, x₂) = x₁`, certifying that `U ≤ ker T`, `U ≠ ⊥`,
`U ≠ ⊤`, `T ≠ 0`, and that `T` factors uniquely through `U.mkQ`.
-/
lemma universal_property_quotient_witness :
    ∃ (U : Submodule ℝ (ℝ × ℝ)) (T : (ℝ × ℝ) →ₗ[ℝ] ℝ),
      U ≤ LinearMap.ker T ∧
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      T ≠ 0 ∧
      ∃! S : ((ℝ × ℝ) ⧸ U) →ₗ[ℝ] ℝ, S.comp U.mkQ = T := by
  let U : Submodule ℝ (ℝ × ℝ) :=
    { carrier := { p : ℝ × ℝ | p.1 = 0 }
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Prod.fst_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, smul_eq_mul] at ha ⊢
        rw [ha, mul_zero] }
  let T : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have hU : U ≤ LinearMap.ker T := by
    intro p hp
    exact hp
  refine ⟨U, T, hU, ?_, ?_, ?_, (universal_property_quotient U T).mpr hU⟩
  · intro h_bot
    have h_mem : ((0, 1) : ℝ × ℝ) ∈ U := rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h_one : (1 : ℝ) = 0 := congrArg Prod.snd h_mem
    norm_num at h_one
  · intro h_top
    have h_mem : ((1, 0) : ℝ × ℝ) ∈ U := by
      rw [h_top]
      trivial
    change (1 : ℝ) = 0 at h_mem
    norm_num at h_mem
  · intro h_zero
    have h_one : T (1, 0) = 0 := by
      rw [h_zero]
      rfl
    change (1 : ℝ) = 0 at h_one
    norm_num at h_one

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_quotient_bot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient_bot

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_quotient_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_quotient_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.universal_property_quotient_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms universal_property_quotient_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5
