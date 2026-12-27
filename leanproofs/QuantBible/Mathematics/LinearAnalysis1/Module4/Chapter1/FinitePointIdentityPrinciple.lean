import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Defs

/-!
# Finite-Point Polynomial Identity Principle

Source markdown proof:
`src/Mathematics/Linear Analysis 1/Module 4 - Polynomials/Proofs and Derivations/`
`Proof of Finite-Point Polynomial Identity Principle.md`

For any field `F`, natural number `m`, and polynomials `p q : Polynomial F` with
`p.natDegree ≤ m` and `q.natDegree ≤ m`, if `p` and `q` agree on a finite set
`s : Finset F` of cardinality `m + 1`, then `p = q`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

/-- Finite-point polynomial identity principle: two polynomials of degree at most `m`
over a field `F` that agree on `m + 1` distinct points must be equal. -/
theorem finitePoint_identity_principle {F : Type*} [Field F] {m : ℕ}
    {p q : Polynomial F} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    {s : Finset F} (hs : s.card = m + 1)
    (heq : ∀ z ∈ s, p.eval z = q.eval z) : p = q := by
  by_contra hne
  have hh : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (p - q).natDegree ≤ m :=
    le_trans (Polynomial.natDegree_sub_le p q) (max_le hp hq)
  have hsub : s.val ≤ (p - q).roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro z hz
    rw [Polynomial.mem_roots hh, Polynomial.IsRoot.def, Polynomial.eval_sub, heq z hz, sub_self]
  have hcard : s.card ≤ (p - q).natDegree := by
    calc s.card = s.val.card := rfl
      _ ≤ (p - q).roots.card := Multiset.card_le_card hsub
      _ ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- Non-degenerate witness over `ℚ`: `m = 2`, `s = {-1, 0, 1}`, and
`p = q = X ^ 2 + 1`. -/
theorem witness_finitePoint_identity_principle :
    let p : Polynomial ℚ := X ^ 2 + 1
    let s : Finset ℚ := {-1, 0, 1}
    p.natDegree ≤ 2 ∧ s.card = 3 ∧ (∀ z ∈ s, p.eval z = p.eval z) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · compute_degree!
  · decide

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.finitePoint_identity_principle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finitePoint_identity_principle

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
