-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Integrability of the Product of Integrable Functions
# Markdown Proof: [[Proof of the Integrability of the Product of Integrable Functions]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.13(a) (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The classical Riemann integrability predicate `f ∈ ℛ[a, b]` is expressed using
  Mathlib's canonical `IntervalIntegrable f MeasureTheory.volume a b`. Because
  classical Riemann integrability implies boundedness on `[a, b]` whereas
  Mathlib's Lebesgue `IntervalIntegrable` does not enforce pointwise boundedness,
  uniform pointwise bounds on `f` and `g` over `[a, b]` are exposed explicitly as
  atomic premises. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the algebraic polarization identity expressing a real product as a
difference of scaled squares.
-/
private lemma polarization_identity (u v : ℝ) :
    u * v = (1 / 4 : ℝ) * (u + v) ^ 2 - (1 / 4 : ℝ) * (u - v) ^ 2 := by
  ring

/--
Establishes that the square of a bounded interval-integrable function on
`[a, b]` is interval-integrable on `[a, b]`.
-/
private lemma intervalIntegrable_sq_of_bound
    (u : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (h_u_int : IntervalIntegrable u volume a b)
    (h_u_bound : ∀ x ∈ Set.Icc a b, |u x| ≤ M) :
    IntervalIntegrable (fun x => u x ^ 2) volume a b := by
  have h_le : a ≤ b := le_of_lt h_order
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h_le] at h_u_int ⊢
  have h_sq_meas : AEStronglyMeasurable (fun x => u x ^ 2) (volume.restrict (Set.Ioc a b)) :=
    (continuous_pow 2).comp_aestronglyMeasurable h_u_int.aestronglyMeasurable
  have h_sq_bound : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), ‖u x ^ 2‖ ≤ M ^ 2 := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
    intro x hx
    have h_abs : |u x| ≤ M := h_u_bound x (Set.Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (u x)) h_abs 2
  exact IntegrableOn.of_bound measure_Ioc_lt_top h_sq_meas (M ^ 2) h_sq_bound

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that the pointwise product of two bounded interval-integrable
functions on a non-degenerate compact interval `[a, b]` is interval-integrable
on `[a, b]`.
-/
theorem integrability_of_product
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_g_int : IntervalIntegrable g volume a b)
    (h_f_bdd : ∃ M_f : ℝ, 0 < M_f ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M_f)
    (h_g_bdd : ∃ M_g : ℝ, 0 < M_g ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ M_g) :
    IntervalIntegrable (fun x => f x * g x) volume a b := by
  -- Milestone 1: Extract positive uniform bounds for `f` and `g` on `[a, b]`.
  obtain ⟨M_f, _, h_Mf⟩ := h_f_bdd
  obtain ⟨M_g, _, h_Mg⟩ := h_g_bdd
  -- Milestone 2: Establish integrability of `f + g` and `f - g` by linearity.
  have h_add_int : IntervalIntegrable (fun x => f x + g x) volume a b :=
    h_f_int.add h_g_int
  have h_sub_int : IntervalIntegrable (fun x => f x - g x) volume a b :=
    h_f_int.sub h_g_int
  -- Milestone 3: Bound `|f + g|` and `|f - g|` uniformly by `M := M_f + M_g`.
  let M : ℝ := M_f + M_g
  have h_add_bound : ∀ x ∈ Set.Icc a b, |f x + g x| ≤ M := by
    intro x hx
    calc
      |f x + g x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
      _ ≤ M_f + M_g := add_le_add (h_Mf x hx) (h_Mg x hx)
      _ = M := rfl
  have h_sub_bound : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ M := by
    intro x hx
    calc
      |f x - g x| ≤ |f x| + |g x| := abs_sub (f x) (g x)
      _ ≤ M_f + M_g := add_le_add (h_Mf x hx) (h_Mg x hx)
      _ = M := rfl
  -- Milestone 4: Establish integrability of `(f + g)^2` and `(f - g)^2`.
  have h_add_sq_int : IntervalIntegrable (fun x => (f x + g x) ^ 2) volume a b :=
    intervalIntegrable_sq_of_bound (fun x => f x + g x) a b M h_order h_add_int h_add_bound
  have h_sub_sq_int : IntervalIntegrable (fun x => (f x - g x) ^ 2) volume a b :=
    intervalIntegrable_sq_of_bound (fun x => f x - g x) a b M h_order h_sub_int h_sub_bound
  -- Milestone 5: Combine the squared terms via linearity and the polarization identity.
  have h_lin_int :
      IntervalIntegrable
        (fun x => (1 / 4 : ℝ) * (f x + g x) ^ 2 - (1 / 4 : ℝ) * (f x - g x) ^ 2)
        volume a b :=
    (h_add_sq_int.const_mul (1 / 4 : ℝ)).sub (h_sub_sq_int.const_mul (1 / 4 : ℝ))
  have h_eq :
      (fun x => (1 / 4 : ℝ) * (f x + g x) ^ 2 - (1 / 4 : ℝ) * (f x - g x) ^ 2) =
      (fun x => f x * g x) := by
    funext x
    exact (polarization_identity (f x) (g x)).symm
  rw [h_eq] at h_lin_int
  exact h_lin_int

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `integrability_of_product` are jointly
satisfiable by distinct non-constant functions over a non-degenerate closed
interval.
-/
lemma integrability_of_product_witness :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      IntervalIntegrable g volume a b ∧
      (∃ M_f : ℝ, 0 < M_f ∧ ∀ x ∈ Set.Icc a b, |f x| ≤ M_f) ∧
      (∃ M_g : ℝ, 0 < M_g ∧ ∀ x ∈ Set.Icc a b, |g x| ≤ M_g) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ * g x₁ ≠ f x₂ * g x₂) := by
  refine ⟨id, fun x => x + 1, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · exact (continuous_id.add continuous_const).intervalIntegrable 0 1
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact abs_le.mpr ⟨by simp only [id]; linarith [hx.1], hx.2⟩
  · refine ⟨2, by norm_num, ?_⟩
    intro x hx
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integrability_of_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_of_product

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integrability_of_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_of_product_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
