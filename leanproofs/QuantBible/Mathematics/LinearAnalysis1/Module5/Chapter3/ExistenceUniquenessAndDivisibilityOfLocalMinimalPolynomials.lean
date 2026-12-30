/-
# Volume: Mathematics
# Chapter: Linear Analysis 1 / Module 5 / Chapter 3 - Upper-Triangular Matrices
# Target: Proposition: Existence, Uniqueness, and Divisibility of Local Minimal Polynomials
# Markdown Proof: [[Proof of Existence, Uniqueness, and Divisibility of Local Minimal Polynomials]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5C (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The annihilator ideal of `v` under `T` is `{q : F[X] | (Polynomial.aeval T q) v = 0}`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[FiniteDimensional F V]`.
-/

import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Real.Basic

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3

open Polynomial

/--
Establishes the existence, uniqueness, divisibility characterization, and global minimal
polynomial divisibility `p_v ∣ p_T` of the local minimal polynomial of `T` at a vector `v`.
-/
theorem existence_uniqueness_divisibility_local_minpoly
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V)
    (v : V) :
    ∃! p : F[X],
      p.Monic ∧
      Polynomial.aeval T p v = 0 ∧
      (∀ q : F[X], Polynomial.aeval T q v = 0 ↔ p ∣ q) ∧
      p ∣ minpoly F T := by
  let I : Ideal F[X] :=
    { carrier := {q : F[X] | Polynomial.aeval T q v = 0}
      add_mem' := fun {a b} ha hb => by
        change Polynomial.aeval T (a + b) v = 0
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      zero_mem' := by
        change Polynomial.aeval T 0 v = 0
        simp
      smul_mem' := fun c {a} ha => by
        change Polynomial.aeval T (c * a) v = 0
        rw [map_mul, Module.End.mul_apply, ha, map_zero] }
  have h_minpoly_mem : minpoly F T ∈ I := by
    change Polynomial.aeval T (minpoly F T) v = 0
    rw [minpoly.aeval F T, LinearMap.zero_apply]
  have h_ne_bot : I ≠ ⊥ := by
    intro h_bot
    have h_zero : minpoly F T = 0 := by
      have : minpoly F T ∈ (⊥ : Ideal F[X]) := h_bot ▸ h_minpoly_mem
      simpa using this
    exact (minpoly.monic (LinearMap.isIntegral T)).ne_zero h_zero
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
  have hg_ne : g ≠ 0 := by
    intro h0
    apply h_ne_bot
    rw [hg, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]
  let p : F[X] := g * Polynomial.C (g.leadingCoeff)⁻¹
  have hp_monic : p.Monic := by
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
    simp [p, Polynomial.Monic, Polynomial.leadingCoeff_mul, hlc]
  have hp_span : I = Ideal.span {p} := by
    rw [hg, Ideal.submodule_span_eq]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      have h_eq : g = p * Polynomial.C g.leadingCoeff := by
        have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
        simp [p, mul_assoc, ← Polynomial.C_mul, hlc]
      rw [h_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton p))
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton g))
  have hp_iff : ∀ q : F[X], Polynomial.aeval T q v = 0 ↔ p ∣ q := by
    intro q
    change q ∈ I ↔ p ∣ q
    rw [hp_span, Ideal.mem_span_singleton]
  have hp_ann : Polynomial.aeval T p v = 0 := (hp_iff p).mpr (dvd_refl p)
  have hp_dvd_min : p ∣ minpoly F T := (hp_iff (minpoly F T)).mp h_minpoly_mem
  refine ⟨p, ⟨hp_monic, hp_ann, hp_iff, hp_dvd_min⟩, ?_⟩
  rintro p' ⟨hp'_monic, _, hp'_iff, _⟩
  have h1 : p ∣ p' := (hp_iff p').mp ((hp'_iff p').mpr (dvd_refl p'))
  have h2 : p' ∣ p := (hp'_iff p).mp hp_ann
  exact Polynomial.eq_of_monic_of_associated hp'_monic hp_monic (associated_of_dvd_dvd h2 h1)

/--
Certifies that the hypotheses of `existence_uniqueness_divisibility_local_minpoly` are
jointly satisfiable on the nontrivial space `Fin 2 → ℝ` with a nonzero vector.
-/
lemma existence_uniqueness_divisibility_local_minpoly_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      v ≠ 0 ∧ T v ≠ 0 := by
  refine ⟨LinearMap.id, fun i => if i = 0 then 1 else 0, ?_, ?_⟩
  · intro h
    have := congr_fun h 0
    norm_num at this
  · intro h
    have := congr_fun h 0
    norm_num at this

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.existence_uniqueness_divisibility_local_minpoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms existence_uniqueness_divisibility_local_minpoly

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3.existence_uniqueness_divisibility_local_minpoly_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms existence_uniqueness_divisibility_local_minpoly_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter3
