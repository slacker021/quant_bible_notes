-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4 - Invertibility and Isomorphisms
# Target: Proposition: Equivalence of Left and Right Inverses on Equidimensional Spaces
# Markdown Proof: [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Proposition 3.74
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `F ∈ {ℝ, ℂ}` to an arbitrary `Field F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[FiniteDimensional F V]`, `[AddCommGroup W]`, `[Module F W]`,
  `[FiniteDimensional F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the forward implication: on equidimensional finite-dimensional vector spaces,
`S.comp T = LinearMap.id` implies `T.comp S = LinearMap.id`.
-/
private lemma forward_left_right_inverse_equidim
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim : Module.finrank F V = Module.finrank F W)
    (S : V →ₗ[F] W)
    (T : W →ₗ[F] V)
    (h_st : S.comp T = LinearMap.id) :
    T.comp S = LinearMap.id := by
  -- Step 1: Show that T is injective via null space triviality.
  have h_ker : LinearMap.ker T = ⊥ := by
    ext w
    constructor
    · intro hw
      have h_tw : T w = 0 := hw
      have h_w_zero : w = 0 :=
        calc
          w = (LinearMap.id : W →ₗ[F] W) w := rfl
          _ = (S.comp T) w := by rw [← h_st]
          _ = S (T w) := rfl
          _ = S 0 := by rw [h_tw]
          _ = 0 := S.map_zero
      exact h_w_zero
    · intro hw
      have h_w_zero : w = 0 := hw
      simp [h_w_zero]
  have h_inj : Function.Injective T := LinearMap.ker_eq_bot.mp h_ker
  -- Step 2: Deduce surjectivity and hence invertibility from equal finite dimensions.
  have h_surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_dim.symm).mp h_inj
  let e : W ≃ₗ[F] V := LinearEquiv.ofBijective T ⟨h_inj, h_surj⟩
  let T_inv : V →ₗ[F] W := e.symm.toLinearMap
  have h_t_tinv : T.comp T_inv = LinearMap.id := by
    ext v
    exact e.apply_symm_apply v
  -- Step 3: Show S = T_inv by composing S.comp T = id on the right with T_inv.
  have h_s_eq : S = T_inv :=
    calc
      S = S.comp LinearMap.id := (LinearMap.comp_id S).symm
      _ = S.comp (T.comp T_inv) := by rw [← h_t_tinv]
      _ = (S.comp T).comp T_inv := (LinearMap.comp_assoc T_inv T S).symm
      _ = LinearMap.id.comp T_inv := by rw [h_st]
      _ = T_inv := LinearMap.id_comp T_inv
  -- Step 4: Substitute S = T_inv into T.comp S.
  rw [h_s_eq, h_t_tinv]

-- Zone 5: Primary Target Theorem
/--
Establishes that for linear maps `S : V →ₗ[F] W` and `T : W →ₗ[F] V` between finite-dimensional
vector spaces over a field `F` with `Module.finrank F V = Module.finrank F W`, the identity
`S.comp T = LinearMap.id` holds if and only if `T.comp S = LinearMap.id`.
-/
theorem equivalence_left_right_inverses_equidim
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (h_dim : Module.finrank F V = Module.finrank F W)
    (S : V →ₗ[F] W)
    (T : W →ₗ[F] V) :
    S.comp T = LinearMap.id ↔ T.comp S = LinearMap.id := by
  constructor
  · exact forward_left_right_inverse_equidim h_dim S T
  · exact forward_left_right_inverse_equidim h_dim.symm T S

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the shear operators `S(x₁, x₂) = (x₁ + x₂, x₂)` and `T(x₁, x₂) = (x₁ - x₂, x₂)`
on `ℝ × ℝ` provide an explicit non-degenerate witness satisfying all hypotheses simultaneously.
-/
lemma equivalence_left_right_inverses_equidim_witness :
    ∃ (S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (ℝ × ℝ) ∧
      S.comp T = LinearMap.id ∧
      T.comp S = LinearMap.id ∧
      S (1, 0) ≠ S (0, 0) := by
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - p.2, p.2)
      map_add' := fun p q => by
        ext
        · dsimp; ring
        · rfl
      map_smul' := fun c p => by
        ext
        · dsimp; ring
        · rfl }
  have h_st : S.comp T = LinearMap.id := by
    ext <;> dsimp [S, T] <;> ring
  have h_ts : T.comp S = LinearMap.id :=
    (equivalence_left_right_inverses_equidim rfl S T).mp h_st
  have h_nondeg : S (1, 0) ≠ S (0, 0) := by
    intro h
    have h_fst : (1 : ℝ) + 0 = 0 + 0 := congr_arg Prod.fst h
    norm_num at h_fst
  exact ⟨S, T, rfl, h_st, h_ts, h_nondeg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_left_right_inverses_equidim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_left_right_inverses_equidim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_left_right_inverses_equidim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_left_right_inverses_equidim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
