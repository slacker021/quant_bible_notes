-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms
# Target: Proposition: Alternation and Symmetrization Operators on Multilinear Forms
# Markdown Proof: [[Proof of Alternation and Symmetrization Operators on Multilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`, with the explicit hypothesis `(2 : F) ≠ 0`
  mirroring `char(𝔽) ≠ 2`. Finite-dimensionality and nonzeroness of `V`, as well as `m ≥ 1`,
  are not needed for the algebraic identities.
  Additional Lean-only technical typeclasses: `[CommRing F]` (or `[Field F]`), `[AddCommGroup V]`,
  `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 3: Definitions
/--
The alternation operator `Alt` on `m`-linear forms `β : MultilinearMap F (fun _ : Fin m => V) F`:
`Alt(β)(v) = ∑ π ∈ Perm (Fin m), sign(π) • β(v ∘ π)`.
Since `MultilinearMap` is closed under finite sums and scalar multiplication, `altOp β`
is automatically `m`-linear.
-/
noncomputable def altOp
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F :=
  ∑ π : Equiv.Perm (Fin m), Equiv.Perm.sign π • β.domDomCongr π

/--
The symmetrization operator `Sym` on `m`-linear forms `β : MultilinearMap F (fun _ : Fin m => V) F`:
`Sym(β)(v) = ∑ π ∈ Perm (Fin m), β(v ∘ π)`.
Since `MultilinearMap` is closed under finite sums, `symOp β` is automatically `m`-linear.
-/
noncomputable def symOp
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F :=
  ∑ π : Equiv.Perm (Fin m), β.domDomCongr π

-- Zone 4: Evaluation Lemmas
lemma altOp_apply
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (v : Fin m → V) :
    altOp β v = ∑ π : Equiv.Perm (Fin m), Equiv.Perm.sign π • β (v ∘ π) := by
  simp [altOp]
  rfl

lemma symOp_apply
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (v : Fin m → V) :
    symOp β v = ∑ π : Equiv.Perm (Fin m), β (v ∘ π) := by
  simp [symOp]
  rfl

-- Zone 5: Primary Target Theorems
/--
Alternating property of `Alt(β)`: if `char(F) ≠ 2` (i.e., `(2 : F) ≠ 0`) and `v a = v b`
for two distinct indices `a ≠ b`, then `altOp β v = 0`.
-/
theorem altOp_map_eq_zero_of_eq
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hchar : (2 : F) ≠ 0)
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (v : Fin m → V)
    {a b : Fin m}
    (hab : a ≠ b)
    (hv : v a = v b) :
    altOp β v = 0 := by
  have hswap : ∀ i : Fin m, v (Equiv.swap a b i) = v i := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp [Equiv.swap_apply_left, hv]
    · by_cases hib : i = b
      · subst hib
        simp [Equiv.swap_apply_right, hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hneg : altOp β v = -altOp β v := by
    rw [altOp_apply]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    change Equiv.Perm.sign (Equiv.swap a b * π) • β (fun i => v (Equiv.swap a b (π i))) =
      -(Equiv.Perm.sign π • β (v ∘ π))
    rw [map_mul, Equiv.Perm.sign_swap hab, neg_one_mul, Units.neg_smul]
    congr 3
    funext i
    exact hswap (π i)
  have htwo : (2 : F) * altOp β v = 0 := by
    calc (2 : F) * altOp β v
        = altOp β v + altOp β v := two_mul _
      _ = -altOp β v + altOp β v := by conv_lhs => arg 1; rw [hneg]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp htwo).resolve_left hchar

/--
Packaging `altOp β` as an alternating `m`-linear form `V [⋀^Fin m]→ₗ[F] F`.
-/
noncomputable def altOpAlternating
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hchar : (2 : F) ≠ 0)
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) :
    V [⋀^Fin m]→ₗ[F] F :=
  { toMultilinearMap := altOp β
    map_eq_zero_of_eq' := fun v _ _ hv hab =>
      altOp_map_eq_zero_of_eq hchar β v hab hv }

/--
Action of `Alt` on alternating forms: for any `α : V [⋀^Fin m]→ₗ[F] F`,
`Alt(α)(v) = m! • α(v)`.
-/
theorem altOp_of_alternating
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : V [⋀^Fin m]→ₗ[F] F)
    (v : Fin m → V) :
    altOp α.toMultilinearMap v = (Nat.factorial m) • α v := by
  rw [altOp_apply]
  calc ∑ π : Equiv.Perm (Fin m), Equiv.Perm.sign π • α.toMultilinearMap (v ∘ π)
      = ∑ π : Equiv.Perm (Fin m), Equiv.Perm.sign π • (Equiv.Perm.sign π • α v) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          change Equiv.Perm.sign π • α (v ∘ π) = _
          rw [α.map_perm v π]
    _ = ∑ _π : Equiv.Perm (Fin m), α v := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← mul_smul]
          have hsq : Equiv.Perm.sign π * Equiv.Perm.sign π = 1 := Int.units_mul_self _
          rw [hsq, one_smul]
    _ = (Fintype.card (Equiv.Perm (Fin m))) • α v := by
          rw [Finset.sum_const, Finset.card_univ]
    _ = (Nat.factorial m) • α v := by
          rw [Fintype.card_perm, Fintype.card_fin]

/--
Permutation invariance of `Sym(β)`: for any permutation `σ : Equiv.Perm (Fin m)`,
`Sym(β)(v ∘ σ) = Sym(β)(v)`.
-/
theorem symOp_perm_invariant
    {F : Type*} [CommRing F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (β : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (v : Fin m → V)
    (σ : Equiv.Perm (Fin m)) :
    symOp β (v ∘ σ) = symOp β v := by
  rw [symOp_apply, symOp_apply]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ => β (v ∘ ρ))

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises are jointly satisfiable on `V = Fin 2 → ℝ`, `m = 2`,
with `β₀(v) = v 0 0 * v 1 1`:
`Alt(β₀)(e₁, e₂) = 1 ≠ 0`, `Alt(β₀)(v, v) = 0` for all `v`, and
`Sym(β₀)(e₁, e₂) = 1 = Sym(β₀)(e₂, e₁)`.
-/
lemma alternation_and_symmetrization_operators_witness :
    ∃ (β : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => (Fin 2 → ℝ)) ℝ),
      let e₁ : Fin 2 → ℝ := Pi.single 0 1
      let e₂ : Fin 2 → ℝ := Pi.single 1 1
      altOp β ![e₁, e₂] = 1 ∧
      altOp β ![e₁, e₂] ≠ 0 ∧
      (∀ v : Fin 2 → ℝ, altOp β ![v, v] = 0) ∧
      symOp β ![e₁, e₂] = 1 ∧
      symOp β ![e₂, e₁] = symOp β ![e₁, e₂] := by
  let β₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => (Fin 2 → ℝ)) ℝ :=
    MultilinearMap.mk' (fun v => v 0 0 * v 1 1)
      (fun m i x y => by
        fin_cases i
        · simp [Function.update_self, Function.update_of_ne, add_mul]
        · simp [Function.update_self, Function.update_of_ne, mul_add])
      (fun m i c x => by
        fin_cases i
        · simp [Function.update_self, Function.update_of_ne]; ring
        · simp [Function.update_self, Function.update_of_ne]; ring)
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have h_alt : altOp β₀ ![Pi.single 0 1, Pi.single 1 1] = 1 := by
    rw [altOp_apply, huniv, Finset.sum_pair (by decide)]
    simp [β₀]
  have h_sym : symOp β₀ ![Pi.single 0 1, Pi.single 1 1] = 1 := by
    rw [symOp_apply, huniv, Finset.sum_pair (by decide)]
    simp [β₀]
  have h_sym_eq :
      symOp β₀ ![Pi.single 1 1, Pi.single 0 1] =
        symOp β₀ ![Pi.single 0 1, Pi.single 1 1] := by
    have hcomp :
        (![Pi.single 1 1, Pi.single 0 1] : Fin 2 → (Fin 2 → ℝ)) =
          (![Pi.single 0 1, Pi.single 1 1] : Fin 2 → (Fin 2 → ℝ)) ∘ Equiv.swap 0 1 := by
      funext i
      fin_cases i <;> simp
    rw [hcomp]
    exact symOp_perm_invariant β₀ _ (Equiv.swap 0 1)
  refine ⟨β₀, h_alt, ?_, ?_, h_sym, h_sym_eq⟩
  · rw [h_alt]; norm_num
  · intro v
    exact altOp_map_eq_zero_of_eq h2 β₀ ![v, v] (by decide : (0 : Fin 2) ≠ 1) rfl

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.altOp_map_eq_zero_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms altOp_map_eq_zero_of_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.altOp_of_alternating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms altOp_of_alternating

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.symOp_perm_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symOp_perm_invariant

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.alternation_and_symmetrization_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternation_and_symmetrization_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
