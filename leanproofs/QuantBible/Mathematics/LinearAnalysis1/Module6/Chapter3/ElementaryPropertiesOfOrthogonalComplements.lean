-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 3 - Orthogonal Complements and Minimization Problems
# Target: Proposition: Elementary Properties of Orthogonal Complements
# Markdown Proof: [[Proof of Elementary Properties of Orthogonal Complements]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 6.B, Result 6.46
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[RCLike 𝕜]`, covering both `ℝ` and `ℂ` simultaneously.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3

-- Zone 5: Primary Target Theorem (Parts a through f)
section ElementaryProperties

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/--
Part (a): The orthogonal complement of any subset `U ⊆ V` is a subspace of `V`.
-/
theorem orth_comp_is_subspace (U : Set V) :
    ∃ W : Submodule 𝕜 V, (W : Set V) = {v : V | ∀ u ∈ U, inner 𝕜 u v = 0} := by
  refine ⟨{
    carrier := {v : V | ∀ u ∈ U, inner 𝕜 u v = 0}
    zero_mem' := fun u _ => inner_zero_right u
    add_mem' := fun {v w} hv hw u hu => by
      calc
        inner 𝕜 u (v + w) = inner 𝕜 u v + inner 𝕜 u w := inner_add_right u v w
        _ = 0 + 0 := by rw [hv u hu, hw u hu]
        _ = 0 := add_zero 0
    smul_mem' := fun c {v} hv u hu => by
      calc
        inner 𝕜 u (c • v) = c * inner 𝕜 u v := inner_smul_right u v c
        _ = c * 0 := by rw [hv u hu]
        _ = 0 := mul_zero c
  }, rfl⟩

/--
Part (b): The orthogonal complement of `{0}` is the entire space `V`.
-/
theorem orth_comp_zero_eq_univ :
    {v : V | ∀ u ∈ ({0} : Set V), inner 𝕜 u v = 0} = Set.univ := by
  ext v
  constructor
  · intro _
    exact Set.mem_univ v
  · intro _ u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact inner_zero_left v

/--
Part (c): The orthogonal complement of the entire space `V` is `{0}`.
-/
theorem orth_comp_univ_eq_zero :
    {v : V | ∀ u ∈ (Set.univ : Set V), inner 𝕜 u v = 0} = {0} := by
  ext v
  constructor
  · intro hv
    have h_self : inner 𝕜 v v = 0 := hv v (Set.mem_univ v)
    exact Set.mem_singleton_iff.mpr (inner_self_eq_zero.mp h_self)
  · intro hv u _
    rw [Set.mem_singleton_iff.mp hv]
    exact inner_zero_right u

/--
Part (d) (subset form): The intersection of any subset `U ⊆ V` with its orthogonal
complement is contained in `{0}`.
-/
theorem inter_orth_comp_subset_zero (U : Set V) :
    U ∩ {v : V | ∀ u ∈ U, inner 𝕜 u v = 0} ⊆ {0} := by
  intro u hu
  have h_self : inner 𝕜 u u = 0 := hu.2 u hu.1
  exact Set.mem_singleton_iff.mpr (inner_self_eq_zero.mp h_self)

/--
Part (d) (subspace form): If `W` is a subspace of `V`, then `W ∩ W⊥ = {0}`.
-/
theorem submodule_inter_orth_comp_eq_zero (W : Submodule 𝕜 V) :
    (W : Set V) ∩ {v : V | ∀ u ∈ (W : Set V), inner 𝕜 u v = 0} = {0} := by
  apply Set.Subset.antisymm
  · exact inter_orth_comp_subset_zero (W : Set V)
  · intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨W.zero_mem, fun w _ => inner_zero_right w⟩

/--
Part (e): Taking orthogonal complements reverses subset inclusion.
-/
theorem orth_comp_antitone
    {G H : Set V}
    (h_sub : G ⊆ H) :
    {v : V | ∀ u ∈ H, inner 𝕜 u v = 0} ⊆ {v : V | ∀ u ∈ G, inner 𝕜 u v = 0} := by
  intro v hv u hu
  exact hv u (h_sub hu)

/--
Part (f): For any finite list `v_1, ..., v_m ∈ V`, the orthogonal complement of the
generating set equals the orthogonal complement of its span.
-/
theorem orth_comp_range_eq_orth_comp_span
    (m : ℕ)
    (v : Fin m → V) :
    {w : V | ∀ u ∈ Set.range v, inner 𝕜 u w = 0} =
      {w : V | ∀ u ∈ (Submodule.span 𝕜 (Set.range v) : Set V), inner 𝕜 u w = 0} := by
  apply Set.Subset.antisymm
  · intro w hw u hu
    -- Milestone 1: Induct over membership in the span to preserve orthogonality.
    induction hu using Submodule.span_induction with
    | mem x hx => exact hw x hx
    | zero => exact inner_zero_left w
    | add x y _ _ hx hy =>
      calc
        inner 𝕜 (x + y) w = inner 𝕜 x w + inner 𝕜 y w := inner_add_left x y w
        _ = 0 + 0 := by rw [hx, hy]
        _ = 0 := add_zero 0
    | smul c x _ hx =>
      calc
        inner 𝕜 (c • x) w = starRingEnd 𝕜 c * inner 𝕜 x w := inner_smul_left x w c
        _ = starRingEnd 𝕜 c * 0 := by rw [hx]
        _ = 0 := mul_zero _
  · exact orth_comp_antitone Submodule.subset_span

end ElementaryProperties

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all six parts of the proposition are simultaneously satisfied in the
non-degenerate Euclidean space `ℝ²` with `G = {(1, 0)}` and `H = {(1, 0), (0, 1)}`.
-/
lemma elementary_properties_of_orthogonal_complements_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let G : Set (EuclideanSpace ℝ (Fin 2)) := {e₀}
    let H : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    G ⊆ H ∧
    G.Nonempty ∧
    H.Nonempty ∧
    (∃ x ∈ H, x ∉ G) ∧
    (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      (W : Set (EuclideanSpace ℝ (Fin 2))) = {v | ∀ u ∈ G, inner ℝ u v = 0}) ∧
    {v : EuclideanSpace ℝ (Fin 2) | ∀ u ∈ ({0} : Set _), inner ℝ u v = 0} = Set.univ ∧
    {v : EuclideanSpace ℝ (Fin 2) | ∀ u ∈ (Set.univ : Set _), inner ℝ u v = 0} = {0} ∧
    G ∩ {v | ∀ u ∈ G, inner ℝ u v = 0} ⊆ {0} ∧
    {v | ∀ u ∈ H, inner ℝ u v = 0} ⊆ {v | ∀ u ∈ G, inner ℝ u v = 0} ∧
    {w | ∀ u ∈ Set.range ![e₀], inner ℝ u w = 0} =
      {w | ∀ u ∈ (Submodule.span ℝ (Set.range ![e₀]) : Set _), inner ℝ u w = 0} := by
  dsimp only
  have h_sub : ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {EuclideanSpace.single 0 1, EuclideanSpace.single 1 1} := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_insert _ _
  refine ⟨h_sub, Set.singleton_nonempty _, ⟨_, Set.mem_insert _ _⟩, ?_,
    orth_comp_is_subspace _, orth_comp_zero_eq_univ, orth_comp_univ_eq_zero,
    inter_orth_comp_subset_zero _, orth_comp_antitone h_sub,
    orth_comp_range_eq_orth_comp_span 1 _⟩
  refine ⟨EuclideanSpace.single 1 1, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_⟩
  intro h_eq
  have h_coord : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 =
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 :=
    congrArg (fun x => x 1) (Set.mem_singleton_iff.mp h_eq)
  simp at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.orth_comp_is_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_is_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.orth_comp_zero_eq_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_zero_eq_univ

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.orth_comp_univ_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_univ_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.inter_orth_comp_subset_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inter_orth_comp_subset_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.submodule_inter_orth_comp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms submodule_inter_orth_comp_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.orth_comp_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_antitone

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.orth_comp_range_eq_orth_comp_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orth_comp_range_eq_orth_comp_span

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.elementary_properties_of_orthogonal_complements_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_properties_of_orthogonal_complements_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3
