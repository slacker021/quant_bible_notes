-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces (Chapter 1)
# Target: Proposition: Elementary Algebraic Properties of an Inner Product
# Markdown Proof: [[Proof of Elementary Algebraic Properties of an Inner Product]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 6A, Prop. 6.7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (capturing `ℝ` and `ℂ` uniformly) and an arbitrary
  inner product space `V` with `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]`. Mathlib uses the
  physics convention (conjugate-linear in the first slot, linear in the second slot), whereas the
  Markdown note uses the mathematics convention (linear in the first slot, conjugate-linear in the
  second slot). Accordingly, the mathematical pairing `⟨u, v⟩` is written as `inner 𝕜 v u`,
  preserving every algebraic identity verbatim.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1

-- Zone 5: Primary Target Theorems
/--
Establishes the five elementary algebraic properties of an inner product on an arbitrary
(not necessarily finite-dimensional) inner product space `V` over `𝕜` (`ℝ` or `ℂ`):
(a) for every fixed `v : V`, the map `u ↦ ⟨u, v⟩` (written `inner 𝕜 v u`) is a `𝕜`-linear map;
(b) `⟨0, v⟩ = 0` for every `v : V`;
(c) `⟨v, 0⟩ = 0` for every `v : V`;
(d) `⟨u, v + w⟩ = ⟨u, v⟩ + ⟨u, w⟩` for all `u, v, w : V`;
(e) `⟨u, c • v⟩ = starRingEnd 𝕜 c * ⟨u, v⟩` for all `c : 𝕜` and `u, v : V`.
-/
theorem elementary_algebraic_properties_inner_product
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] :
    (∀ v : V, ∃ φ : V →ₗ[𝕜] 𝕜, ∀ u : V, φ u = inner 𝕜 v u) ∧
    (∀ v : V, inner 𝕜 v (0 : V) = 0) ∧
    (∀ v : V, inner 𝕜 (0 : V) v = 0) ∧
    (∀ u v w : V, inner 𝕜 (v + w) u = inner 𝕜 v u + inner 𝕜 w u) ∧
    (∀ (c : 𝕜) (u v : V), inner 𝕜 (c • v) u = starRingEnd 𝕜 c * inner 𝕜 v u) := by
  -- Part (a): Linearity in the first slot (Mathlib's second slot).
  have h_part_a : ∀ v : V, ∃ φ : V →ₗ[𝕜] 𝕜, ∀ u : V, φ u = inner 𝕜 v u := by
    intro v
    refine ⟨{
      toFun := fun u => inner 𝕜 v u
      map_add' := fun u₁ u₂ => inner_add_right v u₁ u₂
      map_smul' := fun c u₁ => by
        simp [inner_smul_right]
    }, fun _ => rfl⟩
  -- Part (b): Zero in the first slot via linearity of φ_v.
  have h_part_b : ∀ v : V, inner 𝕜 v (0 : V) = 0 := by
    intro v
    obtain ⟨φ, hφ⟩ := h_part_a v
    calc
      inner 𝕜 v (0 : V) = φ 0 := (hφ 0).symm
      _ = 0 := map_zero φ
  -- Part (c): Zero in the second slot via conjugate symmetry and part (b).
  have h_part_c : ∀ v : V, inner 𝕜 (0 : V) v = 0 := by
    intro v
    calc
      inner 𝕜 (0 : V) v = starRingEnd 𝕜 (inner 𝕜 v (0 : V)) := (inner_conj_symm (0 : V) v).symm
      _ = starRingEnd 𝕜 (0 : 𝕜) := by rw [h_part_b v]
      _ = 0 := map_zero (starRingEnd 𝕜)
  -- Part (d): Additivity in the second slot via conjugate symmetry and additivity in the first.
  have h_part_d : ∀ u v w : V, inner 𝕜 (v + w) u = inner 𝕜 v u + inner 𝕜 w u := by
    intro u v w
    calc
      inner 𝕜 (v + w) u = starRingEnd 𝕜 (inner 𝕜 u (v + w)) := (inner_conj_symm (v + w) u).symm
      _ = starRingEnd 𝕜 (inner 𝕜 u v + inner 𝕜 u w) := by rw [inner_add_right]
      _ = starRingEnd 𝕜 (inner 𝕜 u v) + starRingEnd 𝕜 (inner 𝕜 u w) :=
          map_add (starRingEnd 𝕜) _ _
      _ = inner 𝕜 v u + inner 𝕜 w u := by rw [inner_conj_symm v u, inner_conj_symm w u]
  -- Part (e): Conjugate homogeneity in the second slot via conjugate symmetry and homogeneity.
  have h_part_e : ∀ (c : 𝕜) (u v : V), inner 𝕜 (c • v) u = starRingEnd 𝕜 c * inner 𝕜 v u := by
    intro c u v
    calc
      inner 𝕜 (c • v) u = starRingEnd 𝕜 (inner 𝕜 u (c • v)) := (inner_conj_symm (c • v) u).symm
      _ = starRingEnd 𝕜 (c * inner 𝕜 u v) := by rw [inner_smul_right]
      _ = starRingEnd 𝕜 c * starRingEnd 𝕜 (inner 𝕜 u v) := map_mul (starRingEnd 𝕜) _ _
      _ = starRingEnd 𝕜 c * inner 𝕜 v u := by rw [inner_conj_symm v u]
  exact ⟨h_part_a, h_part_b, h_part_c, h_part_d, h_part_e⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem hypotheses are jointly satisfiable on the non-degenerate model `V = ℝ`
with `u = 1`, `v = 1`, `w = 1`, and `c = 2`, verifying additivity and zero in the first slot.
-/
lemma elementary_algebraic_properties_inner_product_witness :
    let u : ℝ := 1
    let v : ℝ := 1
    let w : ℝ := 1
    inner ℝ (v + w) u = inner ℝ v u + inner ℝ w u ∧
    inner ℝ v (0 : ℝ) = 0 ∧
    (∃ x y : ℝ, x ≠ y) := by
  refine ⟨?_, ?_, ⟨0, 1, by norm_num⟩⟩
  · rw [inner_add_left]
  · exact inner_zero_right _

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.elementary_algebraic_properties_inner_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_algebraic_properties_inner_product

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.elementary_algebraic_properties_inner_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_algebraic_properties_inner_product_witness

end QuantBible.LinearAnalysis1.Module6.Chapter1
