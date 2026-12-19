import Mathlib

/-!
# Equivalence of Cauchy and Heine Definitions of Functional Limits

Formalization of `Proof of the Equivalence of Cauchy and Heine Definitions.md`
(Real Analysis 1, Module 3, Chapter 2).

For `f : ℝ → ℝ`, a set `E : Set ℝ`, an accumulation point `a` of `E`, and `A : ℝ`:
- The **Cauchy** (`ε-δ`) definition holds:
  `∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ → |f x - A| < ε`.
- If and only if the **Heine** (sequential) definition holds:
  `∀ x : ℕ → ℝ, (∀ n, x n ∈ E ∧ x n ≠ a) → Filter.Tendsto x Filter.atTop (nhds a) →`
  `  Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds A)`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-- The Cauchy (ε-δ) definition of `lim_{E ∋ x → a} f(x) = A`. -/
def CauchyLimit (f : ℝ → ℝ) (E : Set ℝ) (a A : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ → |f x - A| < ε

/-- The Heine (sequential) definition of `lim_{E ∋ x → a} f(x) = A`. -/
def HeineLimit (f : ℝ → ℝ) (E : Set ℝ) (a A : ℝ) : Prop :=
  ∀ x : ℕ → ℝ,
    (∀ n, x n ∈ E ∧ x n ≠ a) →
    Filter.Tendsto x Filter.atTop (nhds a) →
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds A)

/-- Necessity: the Cauchy definition implies the Heine definition. -/
theorem cauchy_implies_heine {f : ℝ → ℝ} {E : Set ℝ} {a A : ℝ}
    (h : CauchyLimit f E a A) : HeineLimit f E a A := by
  intro x hx hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := h ε hε
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim δ hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hmem : x n ∈ E := (hx n).1
  have hne : x n ≠ a := (hx n).2
  have hpos : 0 < |x n - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt : |x n - a| < δ := by
    have := hN n hn
    rwa [Real.dist_eq] at this
  exact hδ_prop (x n) hmem ⟨hpos, hlt⟩

/-- Sufficiency: the Heine definition implies the Cauchy definition (by contraposition). -/
theorem heine_implies_cauchy {f : ℝ → ℝ} {E : Set ℝ} {a A : ℝ}
    (h : HeineLimit f E a A) : CauchyLimit f E a A := by
  by_contra hnc
  simp only [CauchyLimit, not_forall, not_exists, not_and, not_lt] at hnc
  obtain ⟨ε₀, hε₀, hbad⟩ := hnc
  have hchoice : ∀ n : ℕ, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < 1 / ((n : ℝ) + 1) ∧ ε₀ ≤ |f x - A| := by
    intro n
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hxE, ⟨hpos, hlt⟩, hge⟩ := hbad (1 / ((n : ℝ) + 1)) hδ
    exact ⟨x, hxE, hpos, hlt, hge⟩
  choose x hxE hpos hlt hge using hchoice
  have hx_mem_ne : ∀ n, x n ∈ E ∧ x n ≠ a := fun n =>
    ⟨hxE n, sub_ne_zero.mp (abs_pos.mp (hpos n))⟩
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds a) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : 1 / δ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hδ).mp h1
      linarith
    exact lt_trans (hlt n) h2
  have hfx_tendsto : Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds A) :=
    h x hx_mem_ne hx_tendsto
  rw [Metric.tendsto_atTop] at hfx_tendsto
  obtain ⟨N, hN⟩ := hfx_tendsto ε₀ hε₀
  have hltN : |f (x N) - A| < ε₀ := by
    have := hN N le_rfl
    rwa [Real.dist_eq] at this
  exact not_lt_of_ge (hge N) hltN

/-- Proposition: Equivalence of Cauchy and Heine definitions of functional limits. -/
theorem cauchy_heine_equivalence {f : ℝ → ℝ} {E : Set ℝ} {a A : ℝ} :
    CauchyLimit f E a A ↔ HeineLimit f E a A :=
  ⟨cauchy_implies_heine, heine_implies_cauchy⟩

/-- Non-vacuity witness: `f(x) = x` on `Set.univ` has limit `0` at `0` under both definitions. -/
theorem nonvacuity_witness :
    CauchyLimit id Set.univ 0 0 ∧ HeineLimit id Set.univ 0 0 := by
  have hc : CauchyLimit id Set.univ 0 0 := by
    intro ε hε
    exact ⟨ε, hε, fun x _ ⟨_, hlt⟩ => hlt⟩
  exact ⟨hc, cauchy_implies_heine hc⟩

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

section AxiomAudit

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.cauchy_heine_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.cauchy_heine_equivalence

end AxiomAudit
