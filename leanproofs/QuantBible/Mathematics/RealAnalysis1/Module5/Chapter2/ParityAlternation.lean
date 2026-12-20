-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Corollaries 1–3: Parity Alternation Under Differentiation
# Markdown Proof: [[Proof of Parity Alternation Under Differentiation]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  `E : Set ℝ` represents $E \subseteq \mathbb{R}$, `f : ℝ → ℝ` represents $f : E \to \mathbb{R}$,
  `h_symm : ∀ x, x ∈ E ↔ -x ∈ E` represents symmetry around the origin,
  `h_uniq : UniqueDiffOn ℝ E` ensures `derivWithin f E` is uniquely determined on $E$,
  and `h_diff : DifferentiableOn ℝ f E` represents differentiability of $f$ on $E$.
  In Corollary 3, `h_open : IsOpen E`, `h_conn : IsPreconnected E`, and `h_zero : (0 : ℝ) ∈ E`
  model an open interval symmetric around the origin containing $0$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Corollary 1: If `f` is differentiable and even on a symmetric domain `E` with
unique derivatives, then its derivative `derivWithin f E` is odd on `E`.
-/
theorem even_deriv_is_odd
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (h_symm : ∀ x, x ∈ E ↔ -x ∈ E)
    (h_uniq : UniqueDiffOn ℝ E)
    (h_diff : DifferentiableOn ℝ f E)
    (h_even : ∀ x ∈ E, f (-x) = f x) :
    ∀ x ∈ E, derivWithin f E (-x) = -derivWithin f E x := by
  intro x hx
  have hx_neg : -x ∈ E := (h_symm x).mp hx
  have h_maps : Set.MapsTo (fun y : ℝ => -y) E E := fun y hy => (h_symm y).mp hy
  have h_neg : HasDerivWithinAt (fun y : ℝ => -y) (-1) E x :=
    (hasDerivAt_neg x).hasDerivWithinAt
  have h_comp : HasDerivWithinAt (fun y => f (-y)) (derivWithin f E (-x) * (-1)) E x :=
    (h_diff (-x) hx_neg).hasDerivWithinAt.comp x h_neg h_maps
  have h_congr : HasDerivWithinAt f (-derivWithin f E (-x)) E x := by
    have h_eq : Set.EqOn f (fun y => f (-y)) E := fun y hy => (h_even y hy).symm
    have h_comp' : HasDerivWithinAt (fun y => f (-y)) (-derivWithin f E (-x)) E x := by
      simpa [mul_neg_one] using h_comp
    exact h_comp'.congr h_eq (h_even x hx).symm
  have h_deriv : derivWithin f E x = -derivWithin f E (-x) :=
    h_congr.derivWithin (h_uniq x hx)
  linarith

/--
Corollary 2: If `f` is differentiable and odd on a symmetric domain `E` with
unique derivatives, then its derivative `derivWithin f E` is even on `E`.
-/
theorem odd_deriv_is_even
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (h_symm : ∀ x, x ∈ E ↔ -x ∈ E)
    (h_uniq : UniqueDiffOn ℝ E)
    (h_diff : DifferentiableOn ℝ f E)
    (h_odd : ∀ x ∈ E, f (-x) = -f x) :
    ∀ x ∈ E, derivWithin f E (-x) = derivWithin f E x := by
  intro x hx
  have hx_neg : -x ∈ E := (h_symm x).mp hx
  have h_maps : Set.MapsTo (fun y : ℝ => -y) E E := fun y hy => (h_symm y).mp hy
  have h_neg : HasDerivWithinAt (fun y : ℝ => -y) (-1) E x :=
    (hasDerivAt_neg x).hasDerivWithinAt
  have h_comp : HasDerivWithinAt (fun y => f (-y)) (derivWithin f E (-x) * (-1)) E x :=
    (h_diff (-x) hx_neg).hasDerivWithinAt.comp x h_neg h_maps
  have h_congr : HasDerivWithinAt (fun y => -f y) (-derivWithin f E (-x)) E x := by
    have h_eq : Set.EqOn (fun y => -f y) (fun y => f (-y)) E := fun y hy => (h_odd y hy).symm
    have h_comp' : HasDerivWithinAt (fun y => f (-y)) (-derivWithin f E (-x)) E x := by
      simpa [mul_neg_one] using h_comp
    exact h_comp'.congr h_eq (h_odd x hx).symm
  have h_neg_f : HasDerivWithinAt (fun y => -f y) (-derivWithin f E x) E x :=
    (h_diff x hx).hasDerivWithinAt.neg
  have h_eq1 : derivWithin (fun y => -f y) E x = -derivWithin f E (-x) :=
    h_congr.derivWithin (h_uniq x hx)
  have h_eq2 : derivWithin (fun y => -f y) E x = -derivWithin f E x :=
    h_neg_f.derivWithin (h_uniq x hx)
  linarith

/--
Corollary 3: On an open symmetric interval `E ⊆ ℝ` containing `0`, a differentiable
function `f` has an odd derivative on `E` if and only if `f` is even on `E`.
-/
theorem deriv_odd_iff_even
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (h_open : IsOpen E)
    (h_conn : IsPreconnected E)
    (h_zero : (0 : ℝ) ∈ E)
    (h_symm : ∀ x, x ∈ E ↔ -x ∈ E)
    (h_diff : DifferentiableOn ℝ f E) :
    (∀ x ∈ E, derivWithin f E (-x) = -derivWithin f E x) ↔
    (∀ x ∈ E, f (-x) = f x) := by
  constructor
  · intro h_odd_deriv x hx
    let H : ℝ → ℝ := fun y => f y - f (-y)
    have h_H_deriv : ∀ y ∈ E, HasDerivWithinAt H 0 E y := by
      intro y hy
      have hy_neg : -y ∈ E := (h_symm y).mp hy
      have h_maps : Set.MapsTo (fun z : ℝ => -z) E E := fun z hz => (h_symm z).mp hz
      have h_neg : HasDerivWithinAt (fun z : ℝ => -z) (-1) E y :=
        (hasDerivAt_neg y).hasDerivWithinAt
      have h_comp : HasDerivWithinAt (fun z => f (-z)) (-derivWithin f E (-y)) E y := by
        have h := (h_diff (-y) hy_neg).hasDerivWithinAt.comp y h_neg h_maps
        simpa [Function.comp_def, mul_neg_one] using h
      have h_sub : HasDerivWithinAt H (derivWithin f E y - (-derivWithin f E (-y))) E y :=
        (h_diff y hy).hasDerivWithinAt.sub h_comp
      have h_zero_val : derivWithin f E y - (-derivWithin f E (-y)) = 0 := by
        have := h_odd_deriv y hy
        linarith
      simpa [h_zero_val] using h_sub
    have h_H_diff : DifferentiableOn ℝ H E := fun y hy => (h_H_deriv y hy).differentiableWithinAt
    have h_H_fderiv_zero : ∀ y ∈ E, fderivWithin ℝ H E y = 0 := by
      intro y hy
      have hf : HasFDerivWithinAt H (0 : ℝ →L[ℝ] ℝ) E y := by
        simpa using (h_H_deriv y hy).hasFDerivWithinAt
      exact hf.fderivWithin (h_open.uniqueDiffOn y hy)
    have h_conv : Convex ℝ E := (isPreconnected_iff_ordConnected.mp h_conn).convex
    have h_const : H x = H 0 :=
      h_conv.is_const_of_fderivWithin_eq_zero h_H_diff h_H_fderiv_zero hx h_zero
    have h_H0 : H 0 = 0 := by
      dsimp only [H]
      simp
    have h_Hx : f x - f (-x) = 0 := by
      calc f x - f (-x) = H x := rfl
        _ = H 0 := h_const
        _ = 0 := h_H0
    linarith
  · exact even_deriv_is_odd E f h_symm h_open.uniqueDiffOn h_diff

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `even_deriv_is_odd`, `odd_deriv_is_even`, and
`deriv_odd_iff_even` are jointly satisfiable by concrete non-constant functions
(`x ↦ x^2` and `x ↦ x`) on the open symmetric interval `Set.univ`.
-/
lemma parity_alternation_witness :
    ∃ (E : Set ℝ) (f_even f_odd : ℝ → ℝ),
      IsOpen E ∧
      IsPreconnected E ∧
      (0 : ℝ) ∈ E ∧
      (∀ x, x ∈ E ↔ -x ∈ E) ∧
      DifferentiableOn ℝ f_even E ∧
      DifferentiableOn ℝ f_odd E ∧
      (∀ x ∈ E, f_even (-x) = f_even x) ∧
      (∀ x ∈ E, f_odd (-x) = -f_odd x) ∧
      f_even 1 ≠ f_even 0 ∧
      f_odd 1 ≠ f_odd 0 := by
  refine ⟨Set.univ, fun x => x ^ 2, fun x => x,
    isOpen_univ, isPreconnected_univ, Set.mem_univ 0,
    fun x => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩,
    fun x _ => by
      have h : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
        (hasDerivAt_id x).mul (hasDerivAt_id x)
      have h_eq : (fun y : ℝ => y ^ 2) = (fun y : ℝ => y * y) := funext fun y => sq y
      rw [h_eq]
      exact h.differentiableAt.differentiableWithinAt,
    differentiable_id.differentiableOn,
    fun x _ => by ring,
    fun x _ => rfl,
    by norm_num,
    by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.even_deriv_is_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms even_deriv_is_odd

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.odd_deriv_is_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_deriv_is_even

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.deriv_odd_iff_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_odd_iff_even

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.parity_alternation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_alternation_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
