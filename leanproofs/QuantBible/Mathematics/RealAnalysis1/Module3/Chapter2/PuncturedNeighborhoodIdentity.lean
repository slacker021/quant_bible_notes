import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Punctured Neighborhood Identity Principle

Formalizes `Proof of the Punctured Neighborhood Identity Principle.md`:
If $E \subseteq \mathbb{R}$, $a$ is an accumulation point of $E$, and $f, g : \mathbb{R} \to \mathbb{R}$
agree on the punctured neighborhood $\mathring{U}_{\delta_0}(a) \cap E$ for some $\delta_0 > 0$,
then for every $L \in \mathbb{R}$:
$$\lim_{E \ni x \to a} f(x) = L \iff \lim_{E \ni x \to a} g(x) = L.$$
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

/-- `pni_hasLimit E a f L` expresses $\lim_{E \ni x \to a} f(x) = L$ via the $\varepsilon$-$\delta$
definition on the punctured neighborhood of $a$ within $E$. -/
def pni_hasLimit (E : Set ℝ) (a : ℝ) (f : ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ → |f x - L| < ε

/-- One-directional implication of the Punctured Neighborhood Identity Principle:
if $f$ and $g$ agree on $\mathring{U}_{\delta_0}(a) \cap E$ and $\lim_{E \ni x \to a} g(x) = L$,
then $\lim_{E \ni x \to a} f(x) = L$. -/
lemma punctured_neighborhood_identity_imp
    {E : Set ℝ} {a L δ₀ : ℝ} {f g : ℝ → ℝ}
    (hδ₀ : 0 < δ₀)
    (heq : ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀ → f x = g x)
    (hg : pni_hasLimit E a g L) :
    pni_hasLimit E a f L := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hbound⟩ := hg ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro x hxE ⟨hpos, hlt⟩
  have hlt₀ : |x - a| < δ₀ := lt_of_lt_of_le hlt (min_le_left δ₀ δ₁)
  have hlt₁ : |x - a| < δ₁ := lt_of_lt_of_le hlt (min_le_right δ₀ δ₁)
  rw [heq x hxE ⟨hpos, hlt₀⟩]
  exact hbound x hxE ⟨hpos, hlt₁⟩

/-- **Lemma (Punctured Neighborhood Identity Principle):**
If $f$ and $g$ agree on $\mathring{U}_{\delta_0}(a) \cap E$ for some $\delta_0 > 0$,
then $\lim_{E \ni x \to a} f(x) = L \iff \lim_{E \ni x \to a} g(x) = L$. -/
theorem punctured_neighborhood_identity
    {E : Set ℝ} {a L δ₀ : ℝ} {f g : ℝ → ℝ}
    (hδ₀ : 0 < δ₀)
    (heq : ∀ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀ → f x = g x) :
    pni_hasLimit E a f L ↔ pni_hasLimit E a g L := by
  constructor
  · exact punctured_neighborhood_identity_imp hδ₀ (fun x hxE h => (heq x hxE h).symm)
  · exact punctured_neighborhood_identity_imp hδ₀ heq

/-- Non-vacuity witness: $f(x) = 1$ for $x \ne 0$ (and $0$ at $x = 0$) and $g(x) = 1$
agree on $\mathring{U}_1(0) \cap \mathbb{R}$, so both have limit $1$ as $x \to 0$. -/
example :
    pni_hasLimit Set.univ 0 (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) 1 ↔
    pni_hasLimit Set.univ 0 (fun _ : ℝ => (1 : ℝ)) 1 := by
  refine punctured_neighborhood_identity (δ₀ := 1) one_pos ?_
  intro x _ ⟨hpos, _⟩
  have hx : x ≠ 0 := by
    intro h
    simp [h] at hpos
  simp [hx]

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.punctured_neighborhood_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms punctured_neighborhood_identity

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
