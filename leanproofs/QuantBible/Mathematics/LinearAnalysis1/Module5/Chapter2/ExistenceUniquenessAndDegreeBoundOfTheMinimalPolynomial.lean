-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Existence, Uniqueness, and Degree Bound of the Minimal Polynomial
# Markdown Proof: [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` is generalized from `ℝ` and `ℂ` to any `[Field F]`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 3: Predicate for Minimal Monic Annihilating Polynomial
/--
A polynomial `p` over `F` is a minimal polynomial of an operator `T : Module.End F V`
if it is monic, annihilates `T`, and has minimal `natDegree` among all monic polynomials
annihilating `T`.
-/
def IsMinimalPoly
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (p : Polynomial F) : Prop :=
  p.Monic ∧
  Polynomial.aeval T p = 0 ∧
  ∀ q : Polynomial F, q.Monic → Polynomial.aeval T q = 0 → p.natDegree ≤ q.natDegree

-- Zone 4: Private Helper Lemma (Step 2 Uniqueness Argument)
/--
Any two monic polynomials annihilating `T` of minimal degree must be equal.
If `p - r ≠ 0`, normalizing by the inverse of its leading coefficient yields a monic
annihilating polynomial of strictly smaller degree, contradicting minimality.
-/
private lemma minimal_poly_unique
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (p r : Polynomial F)
    (hp : IsMinimalPoly T p)
    (hr : IsMinimalPoly T r) :
    p = r := by
  by_contra hne
  have hdiff_ne : p - r ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_eq : p.natDegree = r.natDegree :=
    le_antisymm (hp.2.2 r hr.1 hr.2.1) (hr.2.2 p hp.1 hp.2.1)
  have hdeg_lt : (p - r).natDegree < p.natDegree := by
    by_cases h0 : p.natDegree = 0
    · have hp_eq : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp.1 h0
      have hr_eq : r = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hr.1 (by rw [← hdeg_eq, h0])
      exact absurd (hp_eq.trans hr_eq.symm) hne
    · have hcoeff_eq : p.coeff p.natDegree = r.coeff p.natDegree := by
        rw [hp.1.coeff_natDegree, hdeg_eq, hr.1.coeff_natDegree]
      have hle : (p - r).natDegree ≤ p.natDegree := by
        calc
          (p - r).natDegree ≤ max p.natDegree r.natDegree := Polynomial.natDegree_sub_le p r
          _ = p.natDegree := by rw [hdeg_eq, max_self]
      apply lt_of_le_of_ne hle
      intro heq
      have hlc : (p - r).coeff p.natDegree ≠ 0 := by
        rw [← heq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne
      rw [Polynomial.coeff_sub, hcoeff_eq, sub_self] at hlc
      exact hlc rfl
  let c : F := (p - r).leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdiff_ne
  let q : Polynomial F := Polynomial.C c⁻¹ * (p - r)
  have hq_monic : q.Monic := by
    change (Polynomial.C c⁻¹ * (p - r)).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hc
  have hq_ann : Polynomial.aeval T q = 0 := by
    change Polynomial.aeval T (Polynomial.C c⁻¹ * (p - r)) = 0
    rw [map_mul, map_sub, hp.2.1, hr.2.1, sub_self, mul_zero]
  have hq_deg : q.natDegree = (p - r).natDegree := by
    change (Polynomial.C c⁻¹ * (p - r)).natDegree = (p - r).natDegree
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  have hmin : p.natDegree ≤ q.natDegree := hp.2.2 q hq_monic hq_ann
  omega

-- Zone 5: Primary Target Theorem
/--
For every linear operator `T` on a finite-dimensional vector space `V` over a field `F`,
there exists a unique monic polynomial `p ∈ Polynomial F` of minimal degree annihilating `T`,
and its degree satisfies `p.natDegree ≤ Module.finrank F V`.
-/
theorem exists_unique_minimal_polynomial
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) :
    ∃! p : Polynomial F, IsMinimalPoly T p ∧ p.natDegree ≤ Module.finrank F V := by
  let p : Polynomial F := minpoly F T
  have h_int : IsIntegral F T :=
    ⟨T.charpoly, T.charpoly_monic, LinearMap.aeval_self_charpoly T⟩
  have hp_monic : p.Monic := minpoly.monic h_int
  have hp_ann : Polynomial.aeval T p = 0 := minpoly.aeval F T
  have hp_min : ∀ q : Polynomial F, q.Monic → Polynomial.aeval T q = 0 →
      p.natDegree ≤ q.natDegree := fun q hqm hqa =>
    Polynomial.natDegree_le_natDegree (minpoly.min F T hqm hqa)
  have hp_is_min : IsMinimalPoly T p := ⟨hp_monic, hp_ann, hp_min⟩
  have hp_deg : p.natDegree ≤ Module.finrank F V := by
    calc
      p.natDegree ≤ T.charpoly.natDegree :=
        hp_min T.charpoly T.charpoly_monic (LinearMap.aeval_self_charpoly T)
      _ = Module.finrank F V := LinearMap.charpoly_natDegree T
  refine ⟨p, ⟨hp_is_min, hp_deg⟩, ?_⟩
  intro r hr
  exact minimal_poly_unique T r p hr.1 hp_is_min

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `Fin 2 → ℝ` with diagonal operator
`T(x₁, x₂) = (x₁, 2x₂)`, whose minimal polynomial is `(X - 1)(X - 2)` of degree `2`.
-/
lemma minimal_polynomial_witness :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)) (p : Polynomial ℝ),
      T ≠ 0 ∧
      IsMinimalPoly T p ∧
      p.natDegree = 2 ∧
      p.natDegree ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
  let T : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 2 * x 1
      map_add' := by
        intro x y; ext i; fin_cases i
        · simp
        · simp; ring
      map_smul' := by
        intro c x; ext i; fin_cases i
        · simp
        · simp; ring }
  let p : Polynomial ℝ := (Polynomial.X - 1) * (Polynomial.X - 2)
  have hT_ne : T ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f (fun _ => 1)) h) 0
    simp [T] at h0
  have hp_monic : p.Monic :=
    (Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 2)
  have hp_deg : p.natDegree = 2 := by
    have h1 : (Polynomial.X - Polynomial.C (1 : ℝ)).Monic := Polynomial.monic_X_sub_C 1
    have h2 : (Polynomial.X - Polynomial.C (2 : ℝ)).Monic := Polynomial.monic_X_sub_C 2
    change ((Polynomial.X - Polynomial.C (1 : ℝ)) *
      (Polynomial.X - Polynomial.C (2 : ℝ))).natDegree = 2
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hp_ann : Polynomial.aeval T p = 0 := by
    ext x i
    fin_cases i <;>
      simp [T, p, map_mul, map_sub, map_one, map_ofNat]
  have hp_min : ∀ q : Polynomial ℝ, q.Monic → Polynomial.aeval T q = 0 →
      p.natDegree ≤ q.natDegree := by
    intro q hqm hqa
    rw [hp_deg]
    have hroot1 : q.eval 1 = 0 := by
      have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0]) hqa) 0
      have hpow : ∀ k : ℕ, (T ^ k) ![1, 0] 0 = (1 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ']
          simpa [T] using ih
      have heval : ∀ r : Polynomial ℝ, Polynomial.aeval T r ![1, 0] 0 = r.eval 1 := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
        | monomial k a =>
          simp [Polynomial.aeval_monomial, hpow k]
      rw [heval] at hv
      exact hv
    have hroot2 : q.eval 2 = 0 := by
      have hv := congr_fun (congr_arg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1]) hqa) 1
      have hpow : ∀ k : ℕ, (T ^ k) ![0, 1] 1 = (2 : ℝ) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ']
          simpa [T] using congr_arg (fun t : ℝ => 2 * t) ih
      have heval : ∀ r : Polynomial ℝ, Polynomial.aeval T r ![0, 1] 1 = r.eval 2 := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r₁ r₂ h₁ h₂ => simp [h₁, h₂]
        | monomial k a =>
          simp [Polynomial.aeval_monomial, hpow k]
      rw [heval] at hv
      exact hv
    have hcard : ({1, 2} : Finset ℝ).card ≤ q.roots.card := by
      have hsub : ({1, 2} : Finset ℝ) ⊆ q.roots.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hqm.ne_zero]
        rcases hx with rfl | rfl
        · exact hroot1
        · exact hroot2
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le q.roots)
    have hle : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
    have h2 : ({1, 2} : Finset ℝ).card = 2 := by norm_num
    omega
  have hfinrank : p.natDegree ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    rw [hp_deg, Module.finrank_fin_fun]
  exact ⟨T, p, hT_ne, ⟨hp_monic, hp_ann, hp_min⟩, hp_deg, hfinrank⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.exists_unique_minimal_polynomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_minimal_polynomial

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.minimal_polynomial_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minimal_polynomial_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
