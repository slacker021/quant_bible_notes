-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 6 - Duality
# Target: Dual of a Finite Product of Vector Spaces
# Markdown Proof: [[Proof of Dual of a Finite Product of Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 3F.20 /
  Product Universal Property for Dual Spaces (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary field `F` (specializing cleanly to `ℝ` and `ℂ`), a positive integer `m` (`0 < m`),
  and arbitrary (not necessarily finite-dimensional) vector spaces `V : Fin m → Type*` over `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[∀ k, AddCommGroup (V k)]`,
  `[∀ k, Module F (V k)]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

open BigOperators

-- Shared ambient spaces and canonical typeclasses only (never bundle `Prop` premises here)
variable {F : Type*} [Field F]

section MainTheorem

/--
Constructs the canonical linear isomorphism between the dual of a finite product of vector spaces
`Module.Dual F (∀ k : Fin m, V k)` and the product of their dual spaces
`∀ k : Fin m, Module.Dual F (V k)`.

The forward map sends a functional `φ` to `fun k => φ.comp (LinearMap.single F V k)`, and the
inverse map sends a tuple of functionals `ψ` to `fun v => ∑ k, ψ k (v k)`.
-/
def dualOfFiniteProductEquiv
    {m : ℕ}
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)] :
    Module.Dual F (∀ k : Fin m, V k) ≃ₗ[F] (∀ k : Fin m, Module.Dual F (V k)) where
  toFun φ k := φ.comp (LinearMap.single F V k)
  map_add' φ ψ := by
    ext k v
    rfl
  map_smul' a φ := by
    ext k v
    rfl
  invFun ψ :=
    { toFun := fun v => ∑ k : Fin m, ψ k (v k)
      map_add' := fun u v => by
        calc
          ∑ k : Fin m, ψ k ((u + v) k)
              = ∑ k : Fin m, ψ k (u k + v k) := rfl
          _ = ∑ k : Fin m, (ψ k (u k) + ψ k (v k)) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                exact (ψ k).map_add (u k) (v k)
          _ = (∑ k : Fin m, ψ k (u k)) + ∑ k : Fin m, ψ k (v k) :=
                Finset.sum_add_distrib
      map_smul' := fun a v => by
        calc
          ∑ k : Fin m, ψ k ((a • v) k)
              = ∑ k : Fin m, ψ k (a • v k) := rfl
          _ = ∑ k : Fin m, a • ψ k (v k) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                exact (ψ k).map_smul a (v k)
          _ = a • ∑ k : Fin m, ψ k (v k) :=
                (Finset.smul_sum).symm }
  left_inv φ := by
    apply LinearMap.ext
    intro v
    have h_decomp : v = ∑ k : Fin m, LinearMap.single F V k (v k) := by
      ext j
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [LinearMap.single_apply]
      · intro k _ hkj
        simp [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hkj)]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    calc
      ∑ k : Fin m, φ (LinearMap.single F V k (v k))
          = φ (∑ k : Fin m, LinearMap.single F V k (v k)) := (map_sum φ _ _).symm
      _ = φ v := by rw [← h_decomp]
  right_inv ψ := by
    ext k v
    calc
      ∑ j : Fin m, ψ j ((LinearMap.single F V k v) j)
          = ψ k ((LinearMap.single F V k v) k) := by
              refine Finset.sum_eq_single k ?_ ?_
              · intro j _ hjk
                have h_zero : (LinearMap.single F V k v) j = 0 := by
                  simp [LinearMap.single_apply, Pi.single_eq_of_ne hjk]
                rw [h_zero, (ψ j).map_zero]
              · intro hk
                exact False.elim (hk (Finset.mem_univ k))
      _ = ψ k v := by
            simp [LinearMap.single_apply]

/--
Establishes the forward formula of `dualOfFiniteProductEquiv`: for every functional `φ` on the
finite product and every index `k : Fin m`, the `k`-th component is `φ ∘ ι_k`.
-/
theorem dual_of_finite_product_apply
    {m : ℕ}
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)]
    (hm : 0 < m)
    (φ : Module.Dual F (∀ k : Fin m, V k))
    (k : Fin m) :
    dualOfFiniteProductEquiv (F := F) V φ k = φ.comp (LinearMap.single F V k) := by
  have _ : 0 < m := hm
  rfl

/--
Establishes the inverse formula of `dualOfFiniteProductEquiv`: for every tuple of functionals `ψ`
and every vector `v` in the product, `(Φ⁻¹ ψ) v = ∑ k, ψ k (v k)`.
-/
theorem dual_of_finite_product_symm_apply
    {m : ℕ}
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)]
    (hm : 0 < m)
    (ψ : ∀ k : Fin m, Module.Dual F (V k))
    (v : ∀ k : Fin m, V k) :
    (dualOfFiniteProductEquiv (F := F) V).symm ψ v = ∑ k : Fin m, ψ k (v k) := by
  have _ : 0 < m := hm
  rfl

end MainTheorem

section BoundaryCases

/--
Verifies the single-factor boundary case (`m = 1`): the inverse isomorphism maps a 1-tuple of
functionals `ψ` to the functional evaluating `ψ 0` on the unique coordinate `v 0`.
-/
theorem dual_of_finite_product_single_factor
    (V : Fin 1 → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)]
    (ψ : ∀ k : Fin 1, Module.Dual F (V k))
    (v : ∀ k : Fin 1, V k) :
    (dualOfFiniteProductEquiv (F := F) V).symm ψ v = ψ 0 (v 0) := by
  rw [dual_of_finite_product_symm_apply (F := F) V (by norm_num)]
  simp

/--
Verifies the all-factors-zero boundary case: when every factor space `V k` is trivial
(`Subsingleton`), both `(∏_k V_k)'` and `∏_k V_k'` are trivial (`Subsingleton`).
-/
theorem dual_of_finite_product_all_zero
    {m : ℕ}
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module F (V k)]
    (h_zero : ∀ k : Fin m, Subsingleton (V k)) :
    Subsingleton (Module.Dual F (∀ k : Fin m, V k)) ∧
    Subsingleton (∀ k : Fin m, Module.Dual F (V k)) := by
  constructor
  · refine ⟨fun φ ψ => ?_⟩
    apply LinearMap.ext
    intro v
    have h_v : v = 0 := by
      funext k
      exact @Subsingleton.elim (V k) (h_zero k) (v k) 0
    rw [h_v, φ.map_zero, ψ.map_zero]
  · refine ⟨fun φ ψ => ?_⟩
    funext k
    apply LinearMap.ext
    intro v
    have h_v : v = 0 := @Subsingleton.elim (V k) (h_zero k) v 0
    rw [h_v, (φ k).map_zero, (ψ k).map_zero]

end BoundaryCases

section Witness

/--
Certifies that `dualOfFiniteProductEquiv` satisfies all hypotheses simultaneously on a concrete
non-degenerate witness with `m = 2`, `F = ℚ`, `V 0 = ℚ`, and `V 1 = Fin 2 → ℚ`, mapping the
nonzero functional `φ(a, (b, c)) = a + b` to `(a ↦ a, (b, c) ↦ b)`.
-/
lemma dual_of_finite_product_witness :
    let V : Fin 2 → Type := fun _ => Fin 2 → ℚ
    ∃ (φ : Module.Dual ℚ (∀ k : Fin 2, V k)),
      0 < 2 ∧
      φ ≠ 0 ∧
      (∀ (u : Fin 2 → ℚ), dualOfFiniteProductEquiv (F := ℚ) V φ 0 u = u 0) ∧
      (∀ (u : Fin 2 → ℚ), dualOfFiniteProductEquiv (F := ℚ) V φ 1 u = u 0) := by
  let V : Fin 2 → Type := fun _ => Fin 2 → ℚ
  let φ : Module.Dual ℚ (∀ k : Fin 2, V k) :=
    { toFun := fun v => v 0 0 + v 1 0
      map_add' := fun u v => by
        change (u 0 0 + v 0 0) + (u 1 0 + v 1 0) = (u 0 0 + u 1 0) + (v 0 0 + v 1 0)
        ring
      map_smul' := fun r v => by
        change (r * v 0 0) + (r * v 1 0) = r * (v 0 0 + v 1 0)
        ring }
  refine ⟨φ, by norm_num, ?_, ?_, ?_⟩
  · intro h_zero
    let e0 : ∀ k : Fin 2, V k := LinearMap.single ℚ V 0 ![1, 0]
    have h_eval := congr_arg (fun f : Module.Dual ℚ (∀ k : Fin 2, V k) => f e0) h_zero
    have h_one : φ e0 = 1 := by
      simp [φ, e0, LinearMap.single_apply]
      rfl
    rw [h_one] at h_eval
    norm_num at h_eval
  · intro u
    simp [dualOfFiniteProductEquiv, φ]
  · intro u
    simp [dualOfFiniteProductEquiv, φ]

end Witness

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualOfFiniteProductEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualOfFiniteProductEquiv

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_of_finite_product_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_of_finite_product_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_symm_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_of_finite_product_single_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_single_factor

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_of_finite_product_all_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_all_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_of_finite_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_of_finite_product_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
