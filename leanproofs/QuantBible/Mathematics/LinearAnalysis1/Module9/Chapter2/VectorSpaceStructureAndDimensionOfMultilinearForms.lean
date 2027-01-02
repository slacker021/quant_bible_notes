import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vector Space Structure and Dimension of Multilinear Forms

Formalization of:
1. The subspace structure of `V^{(m)}` (the set of `m`-linear forms `(Fin m → V) → F`)
   inside the function space `(Fin m → V) → F` under pointwise operations.
2. The explicit linear isomorphism `V^{(m)} ≃ₗ[F] ((Fin m → Fin n) → F)` induced by a
   basis `b` of `V` of size `n`.
3. The dimension formula `finrank F (MultilinearMap F (fun _ : Fin m => V) F) = (finrank F V) ^ m`.
4. A non-vacuity witness for `F = ℚ`, `V = Fin 2 → ℚ`, `m = 2`, `β(x, y) = x 0 * y 1`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter2

section MultilinearForms

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A function `β : (Fin m → V) → F` is an `m`-linear form if for every slot `k : Fin m`
and every fixed tuple `u : Fin m → V`, updating slot `k` yields an `F`-linear map on `V`. -/
def IsMultilinearForm (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (m : ℕ) (β : (Fin m → V) → F) : Prop :=
  ∀ (u : Fin m → V) (k : Fin m), IsLinearMap F (fun v => β (Function.update u k v))

/-- The zero function on `Fin m → V` is an `m`-linear form. -/
theorem isMultilinearForm_zero (m : ℕ) :
    IsMultilinearForm F m (0 : (Fin m → V) → F) := by
  intro _ _
  exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- The sum of two `m`-linear forms is an `m`-linear form. -/
theorem isMultilinearForm_add {m : ℕ} {α β : (Fin m → V) → F}
    (hα : IsMultilinearForm F m α) (hβ : IsMultilinearForm F m β) :
    IsMultilinearForm F m (α + β) := by
  intro u k
  refine ⟨fun v w => ?_, fun c v => ?_⟩
  · simp [Pi.add_apply, (hα u k).map_add, (hβ u k).map_add, add_add_add_comm]
  · simp [Pi.add_apply, (hα u k).map_smul, (hβ u k).map_smul]; ring

/-- A scalar multiple of an `m`-linear form is an `m`-linear form. -/
theorem isMultilinearForm_smul {m : ℕ} {β : (Fin m → V) → F} (c : F)
    (hβ : IsMultilinearForm F m β) :
    IsMultilinearForm F m (c • β) := by
  intro u k
  refine ⟨fun v w => ?_, fun d v => ?_⟩
  · simp [Pi.smul_apply, (hβ u k).map_add]; ring
  · simp [Pi.smul_apply, (hβ u k).map_smul]; ring

/-- The set `V^{(m)}` of `m`-linear forms is a submodule of `(Fin m → V) → F`
under pointwise addition and scalar multiplication. -/
def multilinearFormsSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (m : ℕ) :
    Submodule F ((Fin m → V) → F) where
  carrier := { β | IsMultilinearForm F m β }
  zero_mem' := isMultilinearForm_zero m
  add_mem' := isMultilinearForm_add
  smul_mem' := fun c _ h => isMultilinearForm_smul c h

/-- The submodule `multilinearFormsSubmodule F V m` is linearly equivalent to Mathlib's
bundled `MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F`. -/
def multilinearFormsEquiv (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (m : ℕ) :
    multilinearFormsSubmodule F V m ≃ₗ[F]
      MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F where
  toFun β :=
    { toFun := β.val
      map_update_add' := fun u k v w => by convert (β.property u k).map_add v w
      map_update_smul' := fun u k c v => by convert (β.property u k).map_smul c v }
  invFun f :=
    ⟨f.toFun, fun u k =>
      ⟨fun v w => f.map_update_add u k v w, fun c v => f.map_update_smul u k c v⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Given a basis `b` of `V` indexed by `Fin n`, evaluation on tuples of basis vectors
gives a linear equivalence `Φ : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F ≃ₗ[F] ((Fin m → Fin n) → F)`. -/
noncomputable def multilinearBasisEquiv {n m : ℕ} (b : Module.Basis (Fin n) F V) :
    MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F ≃ₗ[F] ((Fin m → Fin n) → F) where
  toFun β j := β (fun r => b (j r))
  invFun c :=
    { toFun := fun v => ∑ j : Fin m → Fin n, c j * ∏ r : Fin m, b.repr (v r) (j r)
      map_update_add' := fun u k v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Function.update_self, map_add, Finsupp.add_apply]
        have hprod :
            ∏ r ∈ Finset.univ.erase k, b.repr (Function.update u k v r) (j r) =
            ∏ r ∈ Finset.univ.erase k, b.repr (u r) (j r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr]
        have hprod' :
            ∏ r ∈ Finset.univ.erase k, b.repr (Function.update u k w r) (j r) =
            ∏ r ∈ Finset.univ.erase k, b.repr (u r) (j r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr]
        have hprod'' :
            ∏ r ∈ Finset.univ.erase k, b.repr (Function.update u k (v + w) r) (j r) =
            ∏ r ∈ Finset.univ.erase k, b.repr (u r) (j r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr]
        rw [hprod, hprod', hprod'', add_mul]
      map_update_smul' := fun u k a v => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [Function.update_self, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have hprod :
            ∏ r ∈ Finset.univ.erase k, b.repr (Function.update u k v r) (j r) =
            ∏ r ∈ Finset.univ.erase k, b.repr (u r) (j r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr]
        have hprod' :
            ∏ r ∈ Finset.univ.erase k, b.repr (Function.update u k (a • v) r) (j r) =
            ∏ r ∈ Finset.univ.erase k, b.repr (u r) (j r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          simp [Finset.ne_of_mem_erase hr]
        rw [hprod, hprod']
        ring }
  left_inv β := by
    ext v
    have h1 : β v = β (fun r => ∑ i : Fin n, b.repr (v r) i • b i) := by
      congr 1; funext r; exact (b.sum_repr (v r)).symm
    rw [h1, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MultilinearMap.map_smul_univ]
    simp [mul_comm]
  right_inv c := by
    funext k
    simp only [MultilinearMap.coe_mk]
    rw [Finset.sum_eq_single k]
    · simp [Module.Basis.repr_self]
    · intro j _ hjk
      have ⟨r, hr⟩ : ∃ r : Fin m, j r ≠ k r := by
        by_contra h
        push Not at h
        exact hjk (funext h)
      have hzero : ∏ s : Fin m, b.repr (b (k s)) (j s) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        simp [Module.Basis.repr_self, hr]
      rw [hzero, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  map_add' α β := by
    funext j; simp
  map_smul' a β := by
    funext j; simp [smul_eq_mul]

/-- Dimension of the space of `m`-linear forms on a finite-dimensional vector space `V`:
`finrank F (MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) = (finrank F V) ^ m`. -/
theorem finrank_multilinearForms [Module.Finite F V] (m : ℕ) :
    Module.finrank F (MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) =
      (Module.finrank F V) ^ m := by
  let b := Module.finBasis F V
  rw [LinearEquiv.finrank_eq (multilinearBasisEquiv (m := m) b), Module.finrank_pi]
  simp [Fintype.card_pi, Fintype.card_fin]

/-- Dimension of the submodule `V^{(m)}` of `m`-linear forms inside `(Fin m → V) → F`:
`finrank F (multilinearFormsSubmodule F V m) = (finrank F V) ^ m`. -/
theorem finrank_multilinearFormsSubmodule [Module.Finite F V] (m : ℕ) :
    Module.finrank F (multilinearFormsSubmodule F V m) = (Module.finrank F V) ^ m := by
  rw [LinearEquiv.finrank_eq (multilinearFormsEquiv F V m), finrank_multilinearForms]

end MultilinearForms

/-- Non-vacuity witness on `F = ℚ`, `V = Fin 2 → ℚ`, `m = 2`:
`β(x, y) = x 0 * y 1` is a nonzero bilinear form in `(ℚ²)^{(2)}` and
`finrank ℚ (multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2) = 4`. -/
theorem nonVacuity_witness :
    let β : (Fin 2 → Fin 2 → ℚ) → ℚ := fun v => v 0 0 * v 1 1
    IsMultilinearForm ℚ 2 β ∧ β ≠ 0 ∧
    Module.finrank ℚ (multilinearFormsSubmodule ℚ (Fin 2 → ℚ) 2) = 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro u k
    fin_cases k
    · refine ⟨fun v w => by simp [add_mul], fun c v => by simp [smul_eq_mul, mul_assoc]⟩
    · refine ⟨fun v w => by simp [mul_add], fun c v => by simp [smul_eq_mul]; ring⟩
  · intro h
    have hval := congrFun h
      (fun i => if i = 0 then (fun j => if j = 0 then 1 else 0) else (fun j => if j = 1 then 1 else 0))
    norm_num at hval
  · rw [finrank_multilinearFormsSubmodule]
    simp

#guard_msgs (drop info) in
#print axioms isMultilinearForm_zero
#guard_msgs (drop info) in
#print axioms isMultilinearForm_add
#guard_msgs (drop info) in
#print axioms isMultilinearForm_smul
#guard_msgs (drop info) in
#print axioms multilinearFormsEquiv
#guard_msgs (drop info) in
#print axioms multilinearBasisEquiv
#guard_msgs (drop info) in
#print axioms finrank_multilinearForms
#guard_msgs (drop info) in
#print axioms finrank_multilinearFormsSubmodule
#guard_msgs (drop info) in
#print axioms nonVacuity_witness

end QuantBible.LinearAnalysis1.Module9.Chapter2
