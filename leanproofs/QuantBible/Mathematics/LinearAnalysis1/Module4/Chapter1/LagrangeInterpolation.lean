import Mathlib.LinearAlgebra.Lagrange

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Theorem: Lagrange Polynomial Interpolation
# Markdown Proof: [[Proof of Lagrange Polynomial Interpolation]]
# Primary Source: Axler, *Linear Algebra Done Right*, and standard Mathlib `Lagrange.interpolate`
# Signature Fidelity Note: Mirrors the Markdown proof for a general field `F` with `m + 1` pairwise
  distinct nodes `z : Fin (m + 1) → F` (encoded by `Function.Injective z`) and target values
  `w : Fin (m + 1) → F`. Uses Mathlib's `Polynomial F`, `Polynomial.natDegree`, `Polynomial.degree`,
  and `Lagrange.interpolate Finset.univ z w`. Additional Lean-only technical typeclasses:
  `[Field F]` and `open scoped Classical` for `Finset.univ` / `Lagrange.interpolate` decidability.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 5: Primary Target Theorems

/--
Explicit realization of Lagrange interpolation: for injective nodes `z : Fin (m + 1) → F`
and target values `w : Fin (m + 1) → F`, the polynomial `Lagrange.interpolate Finset.univ z w`
has `degree < m + 1` (equivalently `natDegree ≤ m`) and evaluates to `w k` at every node `z k`.
-/
theorem lagrange_interpolate_spec {F : Type*} [Field F] {m : ℕ}
    (z w : Fin (m + 1) → F) (hz : Function.Injective z) :
    let p : F[X] := Lagrange.interpolate Finset.univ z w
    p.natDegree ≤ m ∧ ∀ k : Fin (m + 1), p.eval (z k) = w k := by
  intro p
  have h_injOn : Set.InjOn z (Finset.univ : Finset (Fin (m + 1))) := hz.injOn
  have h_deg_lt : p.degree < (Finset.univ : Finset (Fin (m + 1))).card :=
    Lagrange.degree_interpolate_lt w h_injOn
  have h_card : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
  rw [h_card] at h_deg_lt
  constructor
  · have h_nat_lt : p.natDegree < m + 1 ∨ p = 0 := by
      by_cases hp : p = 0
      · exact Or.inr hp
      · left
        have h_eq : p.degree = (p.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hp
        rw [h_eq] at h_deg_lt
        exact_mod_cast h_deg_lt
    rcases h_nat_lt with h_lt | hp
    · omega
    · simp [hp]
  · intro k
    exact Lagrange.eval_interpolate_at_node w h_injOn (Finset.mem_univ k)

/--
Uniqueness of Lagrange interpolation: any polynomial `p : F[X]` with `p.natDegree ≤ m`
matching `w` on `m + 1` distinct nodes `z` equals `Lagrange.interpolate Finset.univ z w`.
-/
theorem eq_lagrange_interpolate {F : Type*} [Field F] {m : ℕ}
    (z w : Fin (m + 1) → F) (hz : Function.Injective z)
    (p : F[X]) (hp_deg : p.natDegree ≤ m) (hp_eval : ∀ k : Fin (m + 1), p.eval (z k) = w k) :
    p = Lagrange.interpolate Finset.univ z w := by
  classical
  have h_spec := lagrange_interpolate_spec z w hz
  set q : F[X] := Lagrange.interpolate Finset.univ z w
  have h_sub_eval : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), (p - q).eval (z k) = 0 := by
    intro k _
    simp [hp_eval k, h_spec.2 k]
  have h_sub_deg : (p - q).natDegree ≤ m := by
    calc
      (p - q).natDegree ≤ max p.natDegree q.natDegree := natDegree_sub_le p q
      _ ≤ m := max_le hp_deg h_spec.1
  have h_sub_zero : p - q = 0 := by
    by_contra hne
    have h_card_le : (Finset.univ.image z).card ≤ (p - q).natDegree := by
      have h_sub : Finset.univ.image z ⊆ (p - q).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact h_sub_eval k hk
      calc
        (Finset.univ.image z).card ≤ (p - q).roots.toFinset.card := Finset.card_le_card h_sub
        _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
        _ ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
    have h_card_eq : (Finset.univ.image z).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hz]
      simp
    omega
  exact sub_eq_zero.mp h_sub_zero

/--
Main theorem: for any field `F`, `m : ℕ`, injective nodes `z : Fin (m + 1) → F`,
and target values `w : Fin (m + 1) → F`, there exists a unique polynomial `p : F[X]`
with `p.natDegree ≤ m` such that `p.eval (z k) = w k` for all `k`.
-/
theorem lagrange_interpolation_existsUnique {F : Type*} [Field F] {m : ℕ}
    (z w : Fin (m + 1) → F) (hz : Function.Injective z) :
    ∃! p : F[X], p.natDegree ≤ m ∧ ∀ k : Fin (m + 1), p.eval (z k) = w k := by
  refine ⟨Lagrange.interpolate Finset.univ z w, lagrange_interpolate_spec z w hz, ?_⟩
  rintro p ⟨hp_deg, hp_eval⟩
  exact eq_lagrange_interpolate z w hz p hp_deg hp_eval

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Exhibits the explicit non-degenerate witness from the Markdown proof:
`m = 1`, nodes `(z₀, z₁) = (0, 1)`, targets `(w₀, w₁) = (2, 5)`, and unique
interpolant `p(z) = 2 + 3z`.
-/
lemma lagrange_interpolation_witness :
    let z : Fin 2 → ℚ := ![0, 1]
    let w : Fin 2 → ℚ := ![2, 5]
    let p : ℚ[X] := C 2 + C 3 * X
    Function.Injective z ∧
    p.natDegree ≤ 1 ∧
    (∀ k : Fin 2, p.eval (z k) = w k) ∧
    p = Lagrange.interpolate Finset.univ z w := by
  intro z w p
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hp_deg : p.natDegree ≤ 1 := by
    dsimp [p]
    calc
      (C (2 : ℚ) + C 3 * X).natDegree
          ≤ max (C (2 : ℚ)).natDegree (C (3 : ℚ) * X).natDegree := natDegree_add_le _ _
      _ ≤ max 0 ((C (3 : ℚ)).natDegree + X.natDegree) := by
          gcongr
          · simp
          · exact natDegree_mul_le
      _ ≤ 1 := by simp
  have hp_eval : ∀ k : Fin 2, p.eval (z k) = w k := by
    intro k
    fin_cases k <;> norm_num [p, z, w]
  exact ⟨hz, hp_deg, hp_eval, eq_lagrange_interpolate z w hz p hp_deg hp_eval⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.lagrange_interpolate_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagrange_interpolate_spec

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.eq_lagrange_interpolate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_lagrange_interpolate

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.lagrange_interpolation_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagrange_interpolation_existsUnique

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.lagrange_interpolation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagrange_interpolation_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
