-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Multilinear Forms and Permutations
# Target: Proposition: Adjacent-Equality Criterion for Alternating Multilinear Forms
# Markdown Proof: [[Proof of Adjacent-Equality Criterion for Alternating Multilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ`. Finite-dimensionality and nonzeroness of `V`,
  and positivity of `m` (the `m = 0` and `m = 1` cases both hold vacuously), are not needed
  for the equivalence.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 3: Private Helper Lemmas
private lemma adjacent_swap_neg
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (h_adj : ∀ (v : Fin m → V) (j : ℕ) (hj : j + 1 < m),
      v ⟨j, by omega⟩ = v ⟨j + 1, hj⟩ → α v = 0)
    (v : Fin m → V) (j : ℕ) (hj : j + 1 < m) :
    let i₁ : Fin m := ⟨j, by omega⟩
    let i₂ : Fin m := ⟨j + 1, hj⟩
    α (Function.update (Function.update v i₁ (v i₂)) i₂ (v i₁)) = -α v := by
  intro i₁ i₂
  have hne : i₁ ≠ i₂ := by
    intro h
    have : j = j + 1 := congrArg Fin.val h
    omega
  have hne' : i₂ ≠ i₁ := hne.symm
  let w := Function.update (Function.update v i₁ (v i₁ + v i₂)) i₂ (v i₁ + v i₂)
  have hw0 : α w = 0 := by
    apply h_adj w j hj
    change w i₁ = w i₂
    simp only [w, Function.update_of_ne hne, Function.update_self]
  have h_expand :
      α w =
        α (Function.update (Function.update v i₁ (v i₁)) i₂ (v i₁)) +
        α (Function.update (Function.update v i₁ (v i₁)) i₂ (v i₂)) +
        (α (Function.update (Function.update v i₁ (v i₂)) i₂ (v i₁)) +
         α (Function.update (Function.update v i₁ (v i₂)) i₂ (v i₂))) := by
    change α (Function.update (Function.update v i₁ (v i₁ + v i₂)) i₂ (v i₁ + v i₂)) = _
    rw [Function.update_comm hne (v i₁ + v i₂) (v i₁ + v i₂) v]
    rw [α.map_update_add]
    rw [Function.update_comm hne' (v i₁ + v i₂) (v i₁) v]
    rw [Function.update_comm hne' (v i₁ + v i₂) (v i₂) v]
    rw [α.map_update_add, α.map_update_add]
  have hd1 : α (Function.update (Function.update v i₁ (v i₁)) i₂ (v i₁)) = 0 := by
    apply h_adj _ j hj
    change Function.update (Function.update v i₁ (v i₁)) i₂ (v i₁) i₁ =
      Function.update (Function.update v i₁ (v i₁)) i₂ (v i₁) i₂
    simp only [Function.update_of_ne hne, Function.update_self]
  have hd2 : α (Function.update (Function.update v i₁ (v i₂)) i₂ (v i₂)) = 0 := by
    apply h_adj _ j hj
    change Function.update (Function.update v i₁ (v i₂)) i₂ (v i₂) i₁ =
      Function.update (Function.update v i₁ (v i₂)) i₂ (v i₂) i₂
    simp only [Function.update_of_ne hne, Function.update_self]
  have hv_eq : Function.update (Function.update v i₁ (v i₁)) i₂ (v i₂) = v := by
    simp only [Function.update_eq_self]
  rw [hd1, hd2, hv_eq, zero_add, add_zero] at h_expand
  rw [hw0] at h_expand
  exact eq_neg_of_add_eq_zero_right h_expand.symm

private lemma equal_entries_vanish_by_dist
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F)
    (h_adj : ∀ (v : Fin m → V) (j : ℕ) (hj : j + 1 < m),
      v ⟨j, by omega⟩ = v ⟨j + 1, hj⟩ → α v = 0) :
    ∀ (d : ℕ) (v : Fin m → V) (j k : Fin m),
      j.val < k.val → k.val - j.val = d + 1 → v j = v k → α v = 0 := by
  intro d
  induction d with
  | zero =>
    intro v j k hlt hdiff hEq
    have hk : k.val = j.val + 1 := by omega
    have hj_lt : j.val + 1 < m := by omega
    apply h_adj v j.val hj_lt
    have hj_eq : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
    have hk_eq : (⟨j.val + 1, hj_lt⟩ : Fin m) = k := Fin.ext hk.symm
    rw [hj_eq, hk_eq]
    exact hEq
  | succ d ih =>
    intro v j k hlt hdiff hEq
    let p : ℕ := k.val - 1
    have hp_lt : p + 1 < m := by omega
    let i₁ : Fin m := ⟨p, by omega⟩
    let i₂ : Fin m := ⟨p + 1, hp_lt⟩
    have hi₂ : i₂ = k := Fin.ext (by change p + 1 = k.val; omega)
    have hji₁ : j ≠ i₁ := by
      intro h
      have : j.val = p := congrArg Fin.val h
      omega
    have hji₂ : j ≠ i₂ := by
      intro h
      have : j.val = p + 1 := congrArg Fin.val h
      omega
    have hi₁i₂ : i₁ ≠ i₂ := by
      intro h
      have : p = p + 1 := congrArg Fin.val h
      omega
    let w := Function.update (Function.update v i₁ (v i₂)) i₂ (v i₁)
    have hswap : α w = -α v := adjacent_swap_neg α h_adj v p hp_lt
    have hw_zero : α w = 0 := by
      apply ih w j i₁
      · change j.val < p; omega
      · change p - j.val = d + 1; omega
      · simp only [w, Function.update_of_ne hji₂, Function.update_of_ne hji₁,
          Function.update_of_ne hi₁i₂, Function.update_self]
        rw [hi₂]
        exact hEq
    rw [hw_zero] at hswap
    exact neg_eq_zero.mp hswap.symm

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
An `m`-linear form `α` over a field `F` is alternating (vanishes whenever two distinct
entries are equal) if and only if it satisfies the adjacent-equality condition (vanishes
whenever two adjacent entries are equal).
-/
theorem adjacent_equality_criterion_alternating
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (α : MultilinearMap (RingHom.id F) (fun _ : Fin m => V) F) :
    (∀ (v : Fin m → V) (j k : Fin m), j ≠ k → v j = v k → α v = 0) ↔
    (∀ (v : Fin m → V) (j : ℕ) (hj : j + 1 < m),
      v ⟨j, by omega⟩ = v ⟨j + 1, hj⟩ → α v = 0) := by
  constructor
  · intro h_alt v j hj hEq
    exact h_alt v ⟨j, by omega⟩ ⟨j + 1, hj⟩
      (by intro h; have : j = j + 1 := congrArg Fin.val h; omega) hEq
  · intro h_adj v j k hne hEq
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact equal_entries_vanish_by_dist α h_adj (k.val - j.val - 1) v j k hlt (by omega) hEq
    · exact equal_entries_vanish_by_dist α h_adj (j.val - k.val - 1) v k j hgt (by omega) hEq.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `adjacent_equality_criterion_alternating` are jointly
satisfiable by the nontrivial alternating bilinear form on `ℝ × ℝ`:
`α₀(v) = (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1`, satisfying `α₀ ![(1, 0), (0, 1)] = 1 ≠ 0`.
-/
lemma adjacent_equality_criterion_alternating_witness :
    ∃ (α : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => ℝ × ℝ) ℝ),
      (∀ (v : Fin 2 → ℝ × ℝ) (j k : Fin 2), j ≠ k → v j = v k → α v = 0) ∧
      (∀ (v : Fin 2 → ℝ × ℝ) (j : ℕ) (hj : j + 1 < 2),
        v ⟨j, by omega⟩ = v ⟨j + 1, hj⟩ → α v = 0) ∧
      α ![(1, 0), (0, 1)] = 1 ∧
      (1 : ℝ) ≠ 0 := by
  let α₀ : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 => ℝ × ℝ) ℝ :=
    { toFun := fun v => (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
      map_update_add' := fun v i x y => by
        have h01 : (0 : Fin 2) ≠ 1 := by intro h; have := congrArg Fin.val h; omega
        have h10 : (1 : Fin 2) ≠ 0 := h01.symm
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
            Function.update_of_ne h10, Prod.fst_add, Prod.snd_add]
          ring
        · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
            Function.update_of_ne h01, Prod.fst_add, Prod.snd_add]
          ring
      map_update_smul' := fun v i c x => by
        have h01 : (0 : Fin 2) ≠ 1 := by intro h; have := congrArg Fin.val h; omega
        have h10 : (1 : Fin 2) ≠ 0 := h01.symm
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Function.update_self,
            Function.update_of_ne h10, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Fin.mk_one, Fin.isValue, Function.update_self,
            Function.update_of_ne h01, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring }
  have h_adj : ∀ (v : Fin 2 → ℝ × ℝ) (j : ℕ) (hj : j + 1 < 2),
      v ⟨j, by omega⟩ = v ⟨j + 1, hj⟩ → α₀ v = 0 := by
    intro v j hj hEq
    have hj0 : j = 0 := by omega
    subst hj0
    change (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 = 0
    have h01 : v 0 = v 1 := hEq
    rw [h01]
    ring
  refine ⟨α₀, (adjacent_equality_criterion_alternating α₀).mpr h_adj, h_adj, ?_, by norm_num⟩
  change (1 : ℝ) * 1 - 0 * 0 = 1
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.adjacent_equality_criterion_alternating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjacent_equality_criterion_alternating

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.adjacent_equality_criterion_alternating_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjacent_equality_criterion_alternating_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
