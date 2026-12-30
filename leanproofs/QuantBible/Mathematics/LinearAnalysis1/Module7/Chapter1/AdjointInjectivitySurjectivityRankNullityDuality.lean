-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint
# Markdown Proof: [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.7 / 7.8
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models $\mathbb{F} \in \{\mathbb{R},
  \mathbb{C}\}$; `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`
  and the analogous instances on `W` model finite-dimensional inner product spaces.
  The non-vacuity witness instantiates $V = \mathbb{R}^2$, $W = \mathbb{R}^3$, and
  $T(x_1, x_2) = (x_1, x_2, 0)$ using `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/--
Establishes that the kernel of the adjoint equals the orthogonal complement of the range.
-/
private lemma ker_adjoint_eq_range_orthogonal
    (T : V →ₗ[𝕜] W) :
    LinearMap.ker (LinearMap.adjoint T) = (LinearMap.range T)ᗮ := by
  ext w
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range]
  constructor
  · intro hw u hu
    rcases hu with ⟨v, rfl⟩
    rw [← LinearMap.adjoint_inner_right, hw, inner_zero_right]
  · intro hw
    have h_self : inner 𝕜 (LinearMap.adjoint T w) (LinearMap.adjoint T w) = 0 := by
      rw [LinearMap.adjoint_inner_right]
      exact hw (T (LinearMap.adjoint T w)) ⟨LinearMap.adjoint T w, rfl⟩
    exact inner_self_eq_zero.mp h_self

/--
Establishes that the range of the adjoint equals the orthogonal complement of the kernel.
-/
private lemma range_adjoint_eq_ker_orthogonal
    (T : V →ₗ[𝕜] W) :
    LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ := by
  have h_ker_adj : LinearMap.ker T = (LinearMap.range (LinearMap.adjoint T))ᗮ := by
    simpa [LinearMap.adjoint_adjoint] using
      ker_adjoint_eq_range_orthogonal (LinearMap.adjoint T)
  calc
    LinearMap.range (LinearMap.adjoint T)
        = (LinearMap.range (LinearMap.adjoint T))ᗮᗮ :=
          (Submodule.orthogonal_orthogonal (LinearMap.range (LinearMap.adjoint T))).symm
    _ = (LinearMap.ker T)ᗮ := by rw [h_ker_adj]

end Helpers

-- Zone 5: Primary Target Theorems
section RankNullityAndDuality

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/--
Establishes that the rank of the adjoint equals the rank of the original linear map
between finite-dimensional inner product spaces.
-/
theorem finrank_range_adjoint_eq_finrank_range
    (T : V →ₗ[𝕜] W) :
    Module.finrank 𝕜 (LinearMap.range (LinearMap.adjoint T)) =
      Module.finrank 𝕜 (LinearMap.range T) := by
  -- Milestone 1: Rewrite the range of the adjoint as the orthogonal complement of `ker T`.
  have h_range_adj :
      LinearMap.range (LinearMap.adjoint T) = (LinearMap.ker T)ᗮ :=
    range_adjoint_eq_ker_orthogonal T
  -- Milestone 2: Apply the orthogonal complement dimension formula to `ker T`.
  have h_orth :
      Module.finrank 𝕜 (LinearMap.ker T) + Module.finrank 𝕜 (LinearMap.ker T)ᗮ =
        Module.finrank 𝕜 V :=
    Submodule.finrank_add_finrank_orthogonal (LinearMap.ker T)
  -- Milestone 3: Apply the Fundamental Theorem of Linear Maps (rank-nullity) to `T`.
  have h_rn :
      Module.finrank 𝕜 (LinearMap.range T) + Module.finrank 𝕜 (LinearMap.ker T) =
        Module.finrank 𝕜 V :=
    LinearMap.finrank_range_add_finrank_ker T
  rw [h_range_adj]
  omega

/--
Establishes the additive nullity duality identity for the adjoint:
$\dim \operatorname{null} T^* + \dim V = \dim \operatorname{null} T + \dim W$.
-/
theorem finrank_ker_adjoint_add_eq
    (T : V →ₗ[𝕜] W) :
    Module.finrank 𝕜 (LinearMap.ker (LinearMap.adjoint T)) + Module.finrank 𝕜 V =
      Module.finrank 𝕜 (LinearMap.ker T) + Module.finrank 𝕜 W := by
  have h_rank :
      Module.finrank 𝕜 (LinearMap.range (LinearMap.adjoint T)) =
        Module.finrank 𝕜 (LinearMap.range T) :=
    finrank_range_adjoint_eq_finrank_range T
  have h_rn_T :
      Module.finrank 𝕜 (LinearMap.range T) + Module.finrank 𝕜 (LinearMap.ker T) =
        Module.finrank 𝕜 V :=
    LinearMap.finrank_range_add_finrank_ker T
  have h_rn_adj :
      Module.finrank 𝕜 (LinearMap.range (LinearMap.adjoint T)) +
        Module.finrank 𝕜 (LinearMap.ker (LinearMap.adjoint T)) =
        Module.finrank 𝕜 W :=
    LinearMap.finrank_range_add_finrank_ker (LinearMap.adjoint T)
  omega

/--
Establishes the nullity duality identity in subtractive form, with the natural-number
subtraction explicitly guarded by `Module.finrank 𝕜 V ≤ Module.finrank 𝕜 (LinearMap.ker T) +
Module.finrank 𝕜 W`.
-/
theorem finrank_ker_adjoint_eq
    (T : V →ₗ[𝕜] W) :
    Module.finrank 𝕜 V ≤ Module.finrank 𝕜 (LinearMap.ker T) + Module.finrank 𝕜 W ∧
      Module.finrank 𝕜 (LinearMap.ker (LinearMap.adjoint T)) =
        Module.finrank 𝕜 (LinearMap.ker T) + Module.finrank 𝕜 W - Module.finrank 𝕜 V := by
  have h_add :
      Module.finrank 𝕜 (LinearMap.ker (LinearMap.adjoint T)) + Module.finrank 𝕜 V =
        Module.finrank 𝕜 (LinearMap.ker T) + Module.finrank 𝕜 W :=
    finrank_ker_adjoint_add_eq T
  omega

/--
Establishes that a linear map between finite-dimensional inner product spaces is injective
if and only if its adjoint is surjective.
-/
theorem injective_iff_surjective_adjoint
    (T : V →ₗ[𝕜] W) :
    Function.Injective T ↔ Function.Surjective (LinearMap.adjoint T) := by
  -- Milestone 1: Express injectivity of `T` via `ker T = ⊥`.
  have h_inj : Function.Injective T ↔ LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot.symm
  -- Milestone 2: Express surjectivity of `T*` via `range T* = ⊤`.
  have h_surj : Function.Surjective (LinearMap.adjoint T) ↔
      LinearMap.range (LinearMap.adjoint T) = ⊤ :=
    LinearMap.range_eq_top.symm
  -- Milestone 3: Relate `ker T = ⊥` to `(ker T)ᗮ = ⊤` using double orthogonal complement.
  have h_orth : LinearMap.ker T = ⊥ ↔ (LinearMap.ker T)ᗮ = ⊤ := by
    constructor
    · intro h
      rw [h, Submodule.bot_orthogonal_eq_top]
    · intro h
      calc
        LinearMap.ker T = (LinearMap.ker T)ᗮᗮ :=
          (Submodule.orthogonal_orthogonal (LinearMap.ker T)).symm
        _ = (⊤ : Submodule 𝕜 V)ᗮ := by rw [h]
        _ = ⊥ := Submodule.top_orthogonal_eq_bot
  rw [h_inj, h_surj, range_adjoint_eq_ker_orthogonal T, h_orth]

/--
Establishes that a linear map between finite-dimensional inner product spaces is surjective
if and only if its adjoint is injective.
-/
theorem surjective_iff_injective_adjoint
    (T : V →ₗ[𝕜] W) :
    Function.Surjective T ↔ Function.Injective (LinearMap.adjoint T) := by
  -- Milestone 1: Express surjectivity of `T` via `range T = ⊤`.
  have h_surj : Function.Surjective T ↔ LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.symm
  -- Milestone 2: Express injectivity of `T*` via `ker T* = ⊥`.
  have h_inj : Function.Injective (LinearMap.adjoint T) ↔
      LinearMap.ker (LinearMap.adjoint T) = ⊥ :=
    LinearMap.ker_eq_bot.symm
  -- Milestone 3: Relate `range T = ⊤` to `(range T)ᗮ = ⊥` using double orthogonal complement.
  have h_orth : LinearMap.range T = ⊤ ↔ (LinearMap.range T)ᗮ = ⊥ := by
    constructor
    · intro h
      rw [h, Submodule.top_orthogonal_eq_bot]
    · intro h
      calc
        LinearMap.range T = (LinearMap.range T)ᗮᗮ :=
          (Submodule.orthogonal_orthogonal (LinearMap.range T)).symm
        _ = (⊥ : Submodule 𝕜 W)ᗮ := by rw [h]
        _ = ⊤ := Submodule.bot_orthogonal_eq_top
  rw [h_surj, h_inj, ker_adjoint_eq_range_orthogonal T, h_orth]

end RankNullityAndDuality

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the rank-nullity and injectivity-surjectivity duality theorems are
jointly instantiated by a non-trivial linear map $T : \mathbb{R}^2 \to \mathbb{R}^3$
given by $T(x_1, x_2) = (x_1, x_2, 0)$.
-/
lemma adjoint_duality_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      Function.Injective T ∧
      Function.Surjective (LinearMap.adjoint T) ∧
      Module.finrank ℝ (LinearMap.range (LinearMap.adjoint T)) =
        Module.finrank ℝ (LinearMap.range T) ∧
      Module.finrank ℝ (LinearMap.ker (LinearMap.adjoint T)) =
        Module.finrank ℝ (LinearMap.ker T) +
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) -
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => x 0
        | ⟨1, _⟩ => x 1
        | ⟨2, _⟩ => 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  have h_inj : Function.Injective T := by
    intro x y hxy
    ext i
    fin_cases i
    · simpa [T] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hxy
    · simpa [T] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hxy
  refine ⟨T, h_inj, (injective_iff_surjective_adjoint T).mp h_inj,
    finrank_range_adjoint_eq_finrank_range T, (finrank_ker_adjoint_eq T).2⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.finrank_range_adjoint_eq_finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_range_adjoint_eq_finrank_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.finrank_ker_adjoint_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_adjoint_add_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.finrank_ker_adjoint_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finrank_ker_adjoint_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.injective_iff_surjective_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_surjective_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.surjective_iff_injective_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_injective_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.adjoint_duality_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_duality_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
