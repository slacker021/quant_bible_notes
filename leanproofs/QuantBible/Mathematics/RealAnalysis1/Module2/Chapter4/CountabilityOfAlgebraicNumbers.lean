-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Volume: Real Analysis 1 (Module 2 - The Space of Real Numbers)
# Chapter: Chapter 4
# Target: Theorem: Countability of the Algebraic Numbers
# Markdown Proof: [[Proof of the Countability of the Algebraic Numbers]]
# Primary Source: Georg Cantor, *Über eine Eigenschaft des Inbegriffes aller reellen algebraischen
  Zahlen*, *Journal für die reine und angewandte Mathematik* 77 (1874), 258–262
  (DOI: `10.1515/crll.1874.77.258`)
# Signature Fidelity Note: Every premise and conclusion mirrors the Markdown statement block 1-to-1.
  The set of real algebraic numbers is defined explicitly as the set of real roots of non-constant
  polynomials with integer coefficients, with a verified bridge lemma to Mathlib's `IsAlgebraic ℤ`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

-- Zone 3: Domain Definitions and Bridge Lemmas
/--
The set of integer-coefficient polynomials of exact degree `n` (with non-zero leading coefficient).

**Reference:** Cantor, *Über eine Eigenschaft des Inbegriffes aller reellen algebraischen
Zahlen*, 1874, pp. 258–262, DOI: `10.1515/crll.1874.77.258`.
-/
def intPolyOfDegree (n : ℕ) : Set (Polynomial ℤ) :=
  {p : Polynomial ℤ | p ≠ 0 ∧ p.natDegree = n}

/--
The collection of all non-constant polynomials with integer coefficients.

**Reference:** Cantor, *Über eine Eigenschaft des Inbegriffes aller reellen algebraischen
Zahlen*, 1874, pp. 258–262, DOI: `10.1515/crll.1874.77.258`.
-/
def nonConstIntPoly : Set (Polynomial ℤ) :=
  ⋃ n ∈ ({k : ℕ | 1 ≤ k} : Set ℕ), intPolyOfDegree n

/--
The set of real roots of an integer-coefficient polynomial `p`.

**Reference:** Cantor, *Über eine Eigenschaft des Inbegriffes aller reellen algebraischen
Zahlen*, 1874, pp. 258–262, DOI: `10.1515/crll.1874.77.258`.
-/
def realRoots (p : Polynomial ℤ) : Set ℝ :=
  {x : ℝ | Polynomial.aeval x p = 0}

/--
The set of real algebraic numbers, defined as real numbers that are roots of some non-constant
polynomial with integer coefficients.

**Reference:** Cantor, *Über eine Eigenschaft des Inbegriffes aller reellen algebraischen
Zahlen*, 1874, pp. 258–262, DOI: `10.1515/crll.1874.77.258`.
-/
def realAlgebraicSet : Set ℝ :=
  {x : ℝ | ∃ p : Polynomial ℤ, 1 ≤ p.natDegree ∧ Polynomial.aeval x p = 0}

/--
Verifies that `realAlgebraicSet` coincides exactly with Mathlib's canonical predicate
`IsAlgebraic ℤ` on `ℝ`.
-/
lemma realAlgebraicSet_eq_isAlgebraic :
    realAlgebraicSet = {x : ℝ | IsAlgebraic ℤ x} := by
  ext x
  constructor
  · rintro ⟨p, hdeg, hroot⟩
    refine ⟨p, ?_, hroot⟩
    intro hp0
    subst hp0
    simp at hdeg
  · rintro ⟨p, hp0, hroot⟩
    refine ⟨p, ?_, hroot⟩
    by_contra hlt
    push Not at hlt
    have hdeg0 : p.natDegree = 0 := Nat.lt_one_iff.mp hlt
    have hconst : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : p.coeff 0 ≠ 0 := by
      intro hc
      apply hp0
      rw [hconst, hc, map_zero]
    rw [hconst, Polynomial.aeval_C] at hroot
    have hzero : p.coeff 0 = 0 := Int.cast_eq_zero.mp hroot
    exact hc0 hzero

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a product of a countable set and a countable set is countable, mirroring the union
decomposition `X ×ˢ Y = ⋃ x ∈ X, ({x} ×ˢ Y)`.
-/
private lemma product_countable_of_union {α β : Type*}
    (X : Set α)
    (Y : Set β)
    (hX : X.Countable)
    (hY : Y.Countable) :
    (X ×ˢ Y).Countable := by
  have h_decomp : X ×ˢ Y = ⋃ x ∈ X, ({x} : Set α) ×ˢ Y := by
    ext ⟨a, b⟩
    simp
  rw [h_decomp]
  refine Set.Countable.biUnion hX ?_
  intro x _hx
  have h_eq : ({x} : Set α) ×ˢ Y = (fun y : β => (x, y)) '' Y := by
    ext ⟨a, b⟩
    simp [eq_comm, and_comm]
  rw [h_eq]
  exact hY.image _

/--
Shows that the set of non-zero integers is countable.
-/
private lemma int_nonzero_countable :
    ({a : ℤ | a ≠ 0} : Set ℤ).Countable :=
  Set.to_countable _

/--
Shows by induction on `n` that `Fin n → ℤ` is countable.
-/
private lemma int_fin_tuple_countable (n : ℕ) :
    Countable (Fin n → ℤ) := by
  induction n with
  | zero =>
    infer_instance
  | succ k ih =>
    let split : (Fin (k + 1) → ℤ) → ℤ × (Fin k → ℤ) :=
      fun f => (f 0, fun i => f i.succ)
    have h_inj : Function.Injective split := by
      intro f g hfg
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst hfg
      · intro j
        exact congrFun (congrArg Prod.snd hfg) j
    exact Function.Injective.countable h_inj

/--
Shows that for every `n : ℕ`, the set `({a : ℤ | a ≠ 0} ×ˢ Set.univ)` representing coefficient
tuples `(a_n, a_{n-1}, ..., a_0)` of degree-`n` integer polynomials is countable.
-/
private lemma coeff_space_countable (n : ℕ) :
    (({a : ℤ | a ≠ 0} : Set ℤ) ×ˢ (Set.univ : Set (Fin n → ℤ))).Countable := by
  have _ : Countable (Fin n → ℤ) := int_fin_tuple_countable n
  exact product_countable_of_union _ _ int_nonzero_countable (Set.to_countable _)

/--
Shows that the set `intPolyOfDegree n` of integer-coefficient polynomials of degree `n` is
countable by mapping each polynomial injectively to its leading coefficient and lower coefficients.
-/
private lemma intPolyOfDegree_countable (n : ℕ) :
    (intPolyOfDegree n).Countable := by
  let coeffMap : Polynomial ℤ → ℤ × (Fin n → ℤ) :=
    fun p => (p.coeff n, fun i => p.coeff i.val)
  have h_maps : Set.MapsTo coeffMap (intPolyOfDegree n)
      (({a : ℤ | a ≠ 0} : Set ℤ) ×ˢ (Set.univ : Set (Fin n → ℤ))) := by
    intro p hp
    refine ⟨?_, Set.mem_univ _⟩
    have hlead : p.coeff n ≠ 0 := by
      rw [← hp.2]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp.1
    exact hlead
  have h_inj : Set.InjOn coeffMap (intPolyOfDegree n) := by
    intro p hp q hq heq
    have htop : p.coeff n = q.coeff n := congrArg Prod.fst heq
    have hlow : ∀ i : Fin n, p.coeff i.val = q.coeff i.val := by
      intro i
      exact congrFun (congrArg Prod.snd heq) i
    ext k
    by_cases hk_lt : k < n
    · exact hlow ⟨k, hk_lt⟩
    · by_cases hk_eq : k = n
      · subst hk_eq
        exact htop
      · have hk_gt : n < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hk_lt) (Ne.symm hk_eq)
        have hp0 : p.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp.2]; exact hk_gt)
        have hq0 : q.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq.2]; exact hk_gt)
        rw [hp0, hq0]
  have : Countable (({a : ℤ | a ≠ 0} : Set ℤ) ×ˢ (Set.univ : Set (Fin n → ℤ))) :=
    (coeff_space_countable n).to_subtype
  let subMap :
      intPolyOfDegree n → (({a : ℤ | a ≠ 0} : Set ℤ) ×ˢ (Set.univ : Set (Fin n → ℤ))) :=
    fun p => ⟨coeffMap p.val, h_maps p.property⟩
  have h_sub_inj : Function.Injective subMap := by
    intro p q hpq
    exact Subtype.ext (h_inj p.property q.property (congrArg Subtype.val hpq))
  have h_sub_cnt : Countable (intPolyOfDegree n) := Function.Injective.countable h_sub_inj
  exact Set.countable_coe_iff.mp h_sub_cnt

/--
Shows that the collection `nonConstIntPoly` of all non-constant integer-coefficient polynomials
is countable as a countable union of countable sets.
-/
private lemma nonConstIntPoly_countable :
    nonConstIntPoly.Countable := by
  unfold nonConstIntPoly
  refine Set.Countable.biUnion (Set.to_countable _) ?_
  intro n _hn
  exact intPolyOfDegree_countable n

/--
Shows that for every non-zero integer polynomial `p`, its set of real roots `realRoots p` is
finite and has cardinality at most `p.natDegree`.
-/
private lemma realRoots_finite_and_card_le (p : Polynomial ℤ) (hp : p ≠ 0) :
    (realRoots p).Finite ∧ (realRoots p).ncard ≤ p.natDegree := by
  let q : Polynomial ℝ := p.map (Int.castRingHom ℝ)
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hp
    ext k
    have hk := congrArg (fun r : Polynomial ℝ => r.coeff k) hq0
    simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hk
    exact Int.cast_eq_zero.mp hk
  have hq_deg : q.natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
  have h_eq : realRoots p = (q.roots.toFinset : Set ℝ) := by
    ext x
    simp only [realRoots, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, q]
    simp [Polynomial.aeval_def, Polynomial.eval_map]
  rw [h_eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  calc
    (q.roots.toFinset : Set ℝ).ncard = q.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := Polynomial.card_roots' q
    _ ≤ p.natDegree := hq_deg

/--
Expresses `realAlgebraicSet` as the union of `realRoots p` over all `p ∈ nonConstIntPoly`.
-/
private lemma realAlgebraicSet_eq_iUnion :
    realAlgebraicSet = ⋃ p ∈ nonConstIntPoly, realRoots p := by
  ext x
  simp only [realAlgebraicSet, nonConstIntPoly, intPolyOfDegree, realRoots,
    Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hdeg, hroot⟩
    have hp_ne : p ≠ 0 := by
      intro hp0
      subst hp0
      simp at hdeg
    exact ⟨p, ⟨p.natDegree, hdeg, hp_ne, rfl⟩, hroot⟩
  · rintro ⟨p, ⟨n, hn, _hp_ne, hdeg⟩, hroot⟩
    exact ⟨p, hdeg ▸ hn, hroot⟩

/--
Shows that every rational number `r = p / q` belongs to `realAlgebraicSet`, as a root of the
degree-`1` integer polynomial `q * X - p`.
-/
private lemma rat_range_subset_realAlgebraicSet :
    Set.range (fun r : ℚ => (r : ℝ)) ⊆ realAlgebraicSet := by
  rintro _ ⟨r, rfl⟩
  let p : ℤ := r.num
  let q : ℤ := r.den
  have hq_pos : 0 < q := Int.natCast_pos.mpr r.pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  let poly : Polynomial ℤ := Polynomial.C q * Polynomial.X - Polynomial.C p
  have hdeg : poly.natDegree = 1 := by
    have h1 : (Polynomial.C q * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X q hq_ne
    have h2 : (Polynomial.C p).natDegree < (Polynomial.C q * Polynomial.X).natDegree := by
      rw [h1, Polynomial.natDegree_C]
      exact Nat.zero_lt_one
    have hsub := Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2
    rw [hsub, h1]
  have hroot : Polynomial.aeval (r : ℝ) poly = 0 := by
    simp only [poly, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    have hqr_eq : (q : ℝ) * (r : ℝ) = (p : ℝ) := by
      have hq_rat : (r.den : ℚ) * r = (r.num : ℚ) := by
        exact Rat.mul_den_eq_num r |> fun h => by linarith
      exact_mod_cast hq_rat
    have hmap_q : (algebraMap ℤ ℝ) q = (q : ℝ) := rfl
    have hmap_p : (algebraMap ℤ ℝ) p = (p : ℝ) := rfl
    rw [hmap_q, hmap_p, hqr_eq, sub_self]
  exact ⟨poly, hdeg ▸ le_rfl, hroot⟩

-- Zone 5: Primary Target Theorem (Late Transcendental Derivation)
/--
Establishes that the set `realAlgebraicSet` of real algebraic numbers is countably infinite
(both countable and infinite).
-/
theorem countability_of_algebraic_numbers :
    realAlgebraicSet.Countable ∧ realAlgebraicSet.Infinite := by
  -- Milestone 1: Express the algebraic numbers as a countable union of finite root sets.
  have h_union : realAlgebraicSet = ⋃ p ∈ nonConstIntPoly, realRoots p :=
    realAlgebraicSet_eq_iUnion
  have h_countable : realAlgebraicSet.Countable := by
    rw [h_union]
    refine Set.Countable.biUnion nonConstIntPoly_countable ?_
    intro p hp
    have hp_ne : p ≠ 0 := by
      simp only [nonConstIntPoly, intPolyOfDegree, Set.mem_iUnion, Set.mem_ofPred_eq] at hp
      rcases hp with ⟨_n, _hn, hp_ne, _hdeg⟩
      exact hp_ne
    exact (realRoots_finite_and_card_le p hp_ne).1.countable
  -- Milestone 2: Embed the infinite set of rationals into `realAlgebraicSet`.
  have h_rat_sub : Set.range (fun r : ℚ => (r : ℝ)) ⊆ realAlgebraicSet :=
    rat_range_subset_realAlgebraicSet
  have h_nat_sub : Set.range (fun n : ℕ => (n : ℝ)) ⊆ Set.range (fun r : ℚ => (r : ℝ)) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℚ), by simp⟩
  have h_nat_inf : (Set.range (fun n : ℕ => (n : ℝ))).Infinite :=
    Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))
  have h_infinite : realAlgebraicSet.Infinite := h_nat_inf.mono (h_nat_sub.trans h_rat_sub)
  exact ⟨h_countable, h_infinite⟩

/--
Restates `countability_of_algebraic_numbers` directly using Mathlib's `IsAlgebraic ℤ` predicate.
-/
theorem isAlgebraic_real_countable_and_infinite :
    ({x : ℝ | IsAlgebraic ℤ x}).Countable ∧ ({x : ℝ | IsAlgebraic ℤ x}).Infinite := by
  rw [← realAlgebraicSet_eq_isAlgebraic]
  exact countability_of_algebraic_numbers

/--
Establishes that the set of real algebraic numbers is in bijection with `ℕ` (denumerable).
-/
theorem algebraic_numbers_equiv_nat :
    Nonempty (realAlgebraicSet ≃ ℕ) := by
  have ⟨h_countable, h_infinite⟩ := countability_of_algebraic_numbers
  have : Countable realAlgebraicSet := h_countable.to_subtype
  have : Infinite realAlgebraicSet := h_infinite.to_subtype
  let : Encodable realAlgebraicSet := Encodable.ofCountable realAlgebraicSet
  let : Denumerable realAlgebraicSet := Denumerable.ofEncodableOfInfinite realAlgebraicSet
  exact ⟨Denumerable.eqv realAlgebraicSet⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `realAlgebraicSet` is non-empty and non-trivial by exhibiting two distinct real
algebraic numbers: the rational root `0` of `X` and the quadratic root `√2` of `X^2 - 2`.
-/
lemma realAlgebraicSet_nondegenerate_witness :
    realAlgebraicSet.Nonempty ∧
    realAlgebraicSet.Nontrivial ∧
    (0 : ℝ) ∈ realAlgebraicSet ∧
    Real.sqrt 2 ∈ realAlgebraicSet ∧
    (0 : ℝ) ≠ Real.sqrt 2 := by
  have h0 : (0 : ℝ) ∈ realAlgebraicSet := by
    refine ⟨Polynomial.X, ?_, ?_⟩
    · simp [Polynomial.natDegree_X]
    · simp
  have hsqrt2 : Real.sqrt 2 ∈ realAlgebraicSet := by
    let p : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 2
    have hdeg : p.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2 : (Polynomial.C (2 : ℤ)).natDegree < (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
        rw [h1, Polynomial.natDegree_C]
        norm_num
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    have hroot : Polynomial.aeval (Real.sqrt 2) p = 0 := by
      simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [hsq]
      norm_num
    exact ⟨p, by omega, hroot⟩
  have hne : (0 : ℝ) ≠ Real.sqrt 2 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    exact ne_of_lt hpos
  exact ⟨⟨0, h0⟩, ⟨0, h0, Real.sqrt 2, hsqrt2, hne⟩, h0, hsqrt2, hne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.realAlgebraicSet_eq_isAlgebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realAlgebraicSet_eq_isAlgebraic

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.countability_of_algebraic_numbers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms countability_of_algebraic_numbers

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.isAlgebraic_real_countable_and_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isAlgebraic_real_countable_and_infinite

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.algebraic_numbers_equiv_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms algebraic_numbers_equiv_nat

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.realAlgebraicSet_nondegenerate_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realAlgebraicSet_nondegenerate_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
