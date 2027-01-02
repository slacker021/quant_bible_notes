import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

/-!
# Vector Space Structure of Bilinear Forms and Linear-Bilinear Triviality

Formalization of the subspace structure of `V^{(2)}` (bilinear forms `V × V → F`)
and the fact that any bilinear form that is also linear on `V × V` must be zero.
-/

namespace QuantBible.LinearAnalysis1.Module9.Chapter1

section BilinearForms

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A function `β : V × V → F` is a bilinear form if fixing either argument yields
an `F`-linear functional on `V`. -/
def IsBilinearForm (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (β : V × V → F) : Prop :=
  (∀ u : V, IsLinearMap F (fun v => β (v, u))) ∧
  (∀ u : V, IsLinearMap F (fun v => β (u, v)))

/-- The zero function on `V × V` is a bilinear form. -/
theorem isBilinearForm_zero : IsBilinearForm F (0 : V × V → F) := by
  refine ⟨?_, ?_⟩
  · intro u
    exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  · intro u
    exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

/-- The sum of two bilinear forms is a bilinear form. -/
theorem isBilinearForm_add {α β : V × V → F}
    (hα : IsBilinearForm F α) (hβ : IsBilinearForm F β) :
    IsBilinearForm F (α + β) := by
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨fun v₁ v₂ => ?_, fun c v => ?_⟩
    · simp [Pi.add_apply, (hα.1 u).map_add, (hβ.1 u).map_add]; ring
    · simp [Pi.add_apply, (hα.1 u).map_smul, (hβ.1 u).map_smul]; ring
  · intro u
    refine ⟨fun v₁ v₂ => ?_, fun c v => ?_⟩
    · simp [Pi.add_apply, (hα.2 u).map_add, (hβ.2 u).map_add]; ring
    · simp [Pi.add_apply, (hα.2 u).map_smul, (hβ.2 u).map_smul]; ring

/-- A scalar multiple of a bilinear form is a bilinear form. -/
theorem isBilinearForm_smul {β : V × V → F} (c : F)
    (hβ : IsBilinearForm F β) :
    IsBilinearForm F (c • β) := by
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨fun v₁ v₂ => ?_, fun d v => ?_⟩
    · simp [Pi.smul_apply, (hβ.1 u).map_add]; ring
    · simp [Pi.smul_apply, (hβ.1 u).map_smul]; ring
  · intro u
    refine ⟨fun v₁ v₂ => ?_, fun d v => ?_⟩
    · simp [Pi.smul_apply, (hβ.2 u).map_add]; ring
    · simp [Pi.smul_apply, (hβ.2 u).map_smul]; ring

/-- The set `V^{(2)}` of bilinear forms forms a subspace of `V × V → F`. -/
def bilinearFormsSubmodule (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Submodule F (V × V → F) where
  carrier := { β | IsBilinearForm F β }
  zero_mem' := isBilinearForm_zero
  add_mem' := isBilinearForm_add
  smul_mem' := fun c _ h => isBilinearForm_smul c h

/-- Linear-bilinear triviality: any bilinear form `β : V × V → F` that is also
linear on the product vector space `V × V` must be identically zero. -/
theorem linear_bilinear_triviality {β : V × V → F}
    (hbil : IsBilinearForm F β) (hlin : IsLinearMap F β) :
    β = 0 := by
  funext ⟨u, v⟩
  have hsplit : (u, v) = (u, (0 : V)) + ((0 : V), v) := by
    ext <;> simp
  have h1 : β (u, v) = β (u, 0) + β (0, v) := by
    rw [hsplit, hlin.map_add]
  have hu0 : β (u, 0) = 0 := (hbil.2 u).map_zero
  have h0v : β (0, v) = 0 := (hbil.1 v).map_zero
  rw [h1, hu0, h0v, add_zero]
  rfl

end BilinearForms

/-- Non-vacuity witness on `V = ℚ`: `α(x, y) = x * y` and `β(x, y) = 2 * x * y` are
nonzero bilinear forms, their sum is bilinear, `α` is not linear on `ℚ × ℚ`, and
`0` is both bilinear and linear. -/
theorem nonVacuity_witness :
    let α : ℚ × ℚ → ℚ := fun p => p.1 * p.2
    let β : ℚ × ℚ → ℚ := fun p => 2 * (p.1 * p.2)
    IsBilinearForm ℚ α ∧ α ≠ 0 ∧
    IsBilinearForm ℚ β ∧ β ≠ 0 ∧
    IsBilinearForm ℚ (α + β) ∧
    ¬ IsLinearMap ℚ α ∧
    IsBilinearForm ℚ (0 : ℚ × ℚ → ℚ) ∧ IsLinearMap ℚ (0 : ℚ × ℚ → ℚ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, isBilinearForm_zero, ?_⟩
  · refine ⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
            fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩
  · intro h
    have := congrFun h (1, 1)
    norm_num at this
  · refine ⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
            fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩
  · intro h
    have := congrFun h (1, 1)
    norm_num at this
  · apply isBilinearForm_add
    · exact ⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
             fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩
    · exact ⟨fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩,
             fun u => ⟨fun v₁ v₂ => by ring, fun c v => by simp [smul_eq_mul]; ring⟩⟩
  · intro hlin
    have hsmul := hlin.map_smul (2 : ℚ) (1, 1)
    norm_num at hsmul
  · exact ⟨fun _ _ => by simp, fun _ _ => by simp⟩

#guard_msgs (drop info) in
#print axioms isBilinearForm_zero
#guard_msgs (drop info) in
#print axioms isBilinearForm_add
#guard_msgs (drop info) in
#print axioms isBilinearForm_smul
#guard_msgs (drop info) in
#print axioms linear_bilinear_triviality
#guard_msgs (drop info) in
#print axioms nonVacuity_witness

end QuantBible.LinearAnalysis1.Module9.Chapter1
