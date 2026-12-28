-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 1 - Invariant Subspaces
# Target: Eigenvalue Correspondence under Complexification and Conjugate Symmetry
# Markdown Proof:
  [[Proof of Eigenvalue Correspondence under Complexification and Conjugate Symmetry]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 9A
  (Complexification), Theorem 9.10 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary real vector space `V` with canonical Mathlib typeclasses `[AddCommGroup V]` and
  `[Module ℝ V]`. Complexification is modeled directly on `V × V` representing `u + iv`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Applies a real-linear operator `T : V →ₗ[ℝ] V` to the complexification `V × V` by
`T_ℂ(u + iv) = Tu + iTv`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 9A,
ISBN: `978-3-031-41026-0`.
-/
def complexifyMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (z : V × V) : V × V :=
  (T z.1, T z.2)

/--
Scalar multiplication of a complex number `lam : ℂ` on the complexification `V × V`
defined by `(a + bi)(u + iv) = (au - bv) + i(av + bu)`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 9A,
ISBN: `978-3-031-41026-0`.
-/
def complexifySmul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ℂ) (z : V × V) : V × V :=
  (lam.re • z.1 - lam.im • z.2, lam.re • z.2 + lam.im • z.1)

/--
Verifies that `complexifyMap` on a purely real vector `(u, 0)` evaluates to `(T u, 0)`.
-/
lemma complexifyMap_real_bridge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) (u : V) :
    complexifyMap T (u, 0) = (T u, 0) := by
  simp [complexifyMap]

/--
Verifies that `complexifySmul` by a real scalar `(lam : ℂ)` acts componentwise as real scalar
multiplication on `V × V`.
-/
lemma complexifySmul_real_bridge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ℝ) (z : V × V) :
    complexifySmul (lam : ℂ) z = (lam • z.1, lam • z.2) := by
  simp [complexifySmul]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that a pair `(u, v) : V × V` is nonzero if and only if its conjugate `(u, -v)`
is nonzero.
-/
private lemma conj_ne_zero_iff {V : Type*} [AddCommGroup V] (u v : V) :
    (u, v) ≠ (0, 0) ↔ (u, -v) ≠ (0, 0) := by
  constructor
  · intro h h_conj
    apply h
    have hu : u = 0 := congrArg Prod.fst h_conj
    have hnv : -v = 0 := congrArg Prod.snd h_conj
    have hv : v = 0 := neg_eq_zero.mp hnv
    exact Prod.ext hu hv
  · intro h h_orig
    apply h
    have hu : u = 0 := congrArg Prod.fst h_orig
    have hv : v = 0 := congrArg Prod.snd h_orig
    exact Prod.ext hu (by simp [hv])

-- Zone 5: Primary Target Theorems
/--
Establishes Part 1: a real scalar `lam ∈ ℝ` is an eigenvalue of `T : V →ₗ[ℝ] V` if and only if
`lam` (viewed in `ℂ`) is an eigenvalue of the complexification `complexifyMap T`.
-/
theorem real_eigenvalue_correspondence
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V)
    (lam : ℝ) :
    (∃ u : V, u ≠ 0 ∧ T u = lam • u) ↔
    (∃ z : V × V, z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul (lam : ℂ) z) := by
  constructor
  · -- Forward direction: λ ∈ σ(T) → λ ∈ σ(T_ℂ)
    rintro ⟨u, hu_ne, hu_eig⟩
    refine ⟨(u, 0), ?_, ?_⟩
    · intro h_zero
      exact hu_ne (congrArg Prod.fst h_zero)
    · calc
        complexifyMap T (u, 0) = (T u, 0) := complexifyMap_real_bridge T u
        _ = (lam • u, 0) := by rw [hu_eig]
        _ = (lam • u, lam • (0 : V)) := by simp
        _ = complexifySmul (lam : ℂ) (u, 0) := (complexifySmul_real_bridge lam (u, 0)).symm
  · -- Converse direction: λ ∈ σ(T_ℂ) → λ ∈ σ(T)
    rintro ⟨⟨u, v⟩, huv_ne, huv_eig⟩
    have h_eq : (T u, T v) = (lam • u, lam • v) := by
      simpa [complexifyMap, complexifySmul] using huv_eig
    have h_Tu : T u = lam • u := congrArg Prod.fst h_eq
    have h_Tv : T v = lam • v := congrArg Prod.snd h_eq
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv_zero
        exact huv_ne (Prod.ext hu hv_zero)
      exact ⟨v, hv, h_Tv⟩
    · exact ⟨u, hu, h_Tu⟩

/--
Establishes Part 2 (eigenvector form): `u + iv` is an eigenvector of `complexifyMap T` with
eigenvalue `lam ∈ ℂ` if and only if `u - iv` is an eigenvector of `complexifyMap T` with
eigenvalue `star lam`.
-/
theorem conjugate_eigenvector_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V)
    (lam : ℂ)
    (u v : V) :
    ((u, v) ≠ (0, 0) ∧ complexifyMap T (u, v) = complexifySmul lam (u, v)) ↔
    ((u, -v) ≠ (0, 0) ∧
      complexifyMap T (u, -v) = complexifySmul (starRingEnd ℂ lam) (u, -v)) := by
  have h_ne : (u, v) ≠ (0, 0) ↔ (u, -v) ≠ (0, 0) := conj_ne_zero_iff u v
  have h_eig_orig :
      complexifyMap T (u, v) = complexifySmul lam (u, v) ↔
      (T u = lam.re • u - lam.im • v ∧ T v = lam.re • v + lam.im • u) := by
    simp [complexifyMap, complexifySmul, Prod.ext_iff]
  have h_eig_conj :
      complexifyMap T (u, -v) = complexifySmul (starRingEnd ℂ lam) (u, -v) ↔
      (T u = lam.re • u - lam.im • v ∧ T v = lam.re • v + lam.im • u) := by
    constructor
    · intro h
      have h1 : T u = lam.re • u - (-lam.im) • (-v) := by
        simpa [complexifyMap, complexifySmul] using congrArg Prod.fst h
      have h2 : -T v = lam.re • (-v) + (-lam.im) • u := by
        simpa [complexifyMap, complexifySmul] using congrArg Prod.snd h
      refine ⟨?_, ?_⟩
      · simpa [neg_smul, smul_neg] using h1
      · have h2' : -T v = -(lam.re • v + lam.im • u) := by
          simpa [smul_neg, neg_smul, add_comm, sub_eq_add_neg, neg_add_rev] using h2
        exact neg_injective h2'
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · simp [complexifyMap, complexifySmul, h1]
      · simp [complexifyMap, complexifySmul, h2]
        exact add_comm _ _
  exact and_congr h_ne (h_eig_orig.trans h_eig_conj.symm)

/--
Establishes Part 2 (eigenvalue form): `lam ∈ ℂ` is an eigenvalue of `complexifyMap T` if and
only if its complex conjugate `starRingEnd ℂ lam` is an eigenvalue of `complexifyMap T`.
-/
theorem conjugate_eigenvalue_symmetry
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V)
    (lam : ℂ) :
    (∃ z : V × V, z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul lam z) ↔
    (∃ z : V × V, z ≠ (0, 0) ∧
      complexifyMap T z = complexifySmul (starRingEnd ℂ lam) z) := by
  constructor
  · rintro ⟨⟨u, v⟩, h_ne, h_eig⟩
    exact ⟨(u, -v), (conjugate_eigenvector_iff T lam u v).mp ⟨h_ne, h_eig⟩⟩
  · rintro ⟨⟨u, v⟩, h_ne, h_eig⟩
    have h_back := (conjugate_eigenvector_iff T (starRingEnd ℂ lam) u v).mp ⟨h_ne, h_eig⟩
    refine ⟨(u, -v), ?_⟩
    simpa [starRingEnd_self_apply] using h_back

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using `V = ℝ × ℝ × ℝ` and
`T(x₁, x₂, x₃) = (2x₁, -x₃, x₂)`: `2` is a real eigenvalue of `T` and `T_ℂ`, while
`i` and `-i` are conjugate non-real eigenvalues of `T_ℂ` with conjugate eigenvectors
`(0, 1, 0) - i(0, 0, 1)` and `(0, 1, 0) + i(0, 0, 1)`.
-/
lemma eigenvalue_correspondence_witness :
    ∃ (T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)),
      (∃ u : ℝ × ℝ × ℝ, u ≠ 0 ∧ T u = (2 : ℝ) • u) ∧
      (∃ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul Complex.I z) ∧
      (∃ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
        z ≠ (0, 0) ∧ complexifyMap T z = complexifySmul (starRingEnd ℂ Complex.I) z) := by
  let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun x => (2 * x.1, -x.2.2, x.2.1)
      map_add' := fun x y => by
        ext <;> simp <;> ring
      map_smul' := fun c x => by
        ext <;> simp <;> ring }
  refine ⟨T, ?_, ?_, ?_⟩
  · refine ⟨(1, 0, 0), ?_, ?_⟩
    · intro h
      have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
      norm_num at h1
    · ext <;> simp [T]
  · refine ⟨((0, 1, 0), (0, 0, -1)), ?_, ?_⟩
    · intro h
      have h1 : (1 : ℝ) = 0 := congrArg (fun p => p.1.2.1) h
      norm_num at h1
    · ext <;> simp [complexifyMap, complexifySmul, T]
  · refine ⟨((0, 1, 0), (0, 0, 1)), ?_, ?_⟩
    · intro h
      have h1 : (1 : ℝ) = 0 := congrArg (fun p => p.1.2.1) h
      norm_num at h1
    · ext <;> simp [complexifyMap, complexifySmul, T]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.complexifyMap_real_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexifyMap_real_bridge

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.complexifySmul_real_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexifySmul_real_bridge

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.real_eigenvalue_correspondence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_eigenvalue_correspondence

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.conjugate_eigenvector_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjugate_eigenvector_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.conjugate_eigenvalue_symmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjugate_eigenvalue_symmetry

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.eigenvalue_correspondence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_correspondence_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
