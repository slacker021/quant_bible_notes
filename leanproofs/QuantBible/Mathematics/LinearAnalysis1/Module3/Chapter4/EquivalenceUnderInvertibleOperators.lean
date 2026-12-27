-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 / Chapter 4 - Invertibility and Isomorphisms
# Target: Propositions 1, 2, and 3: Equivalence of Linear Maps under Invertible Operators
# Markdown Proof: [[Proof of Equivalence of Linear Maps under Invertible Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3D
# Signature Fidelity Note: The theorems are stated over an arbitrary field `F` and
  vector spaces `V`, `W` over `F` (generalizing the Markdown scalars `ℝ` and `ℂ`).
  Invertible linear operators are represented canonically via `LinearEquiv` (`V ≃ₗ[F] V`
  and `W ≃ₗ[F] W`). Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`, and
  `[FiniteDimensional F V]` / `[FiniteDimensional F W]` where stated.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 5: Primary Target Theorems (Multi-Proposition Section Layout)
section Proposition1

/--
Proposition 1: Assuming `W` is finite-dimensional (without assuming `V` is
finite-dimensional), two linear maps `S, T : V →ₗ[F] W` have the same null space
if and only if there exists an invertible operator `E : W ≃ₗ[F] W` such that
`S = E ∘ T`.
-/
theorem equivalence_left_invertible_iff_ker_eq
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [AddCommGroup W]
    [Module F W]
    [FiniteDimensional F W]
    (S T : V →ₗ[F] W) :
    LinearMap.ker S = LinearMap.ker T ↔
      ∃ E : W ≃ₗ[F] W, S = E.toLinearMap.comp T := by
  constructor
  · intro h_ker
    -- Construct the induced linear equivalence between `range T` and `range S`.
    let h_quot_S : (V ⧸ LinearMap.ker S) ≃ₗ[F] LinearMap.range S := S.quotKerEquivRange
    let h_quot_T : (V ⧸ LinearMap.ker T) ≃ₗ[F] LinearMap.range T := T.quotKerEquivRange
    let h_quot_eq : (V ⧸ LinearMap.ker T) ≃ₗ[F] (V ⧸ LinearMap.ker S) :=
      Submodule.quotEquivOfEq (LinearMap.ker T) (LinearMap.ker S) h_ker.symm
    let e_range : LinearMap.range T ≃ₗ[F] LinearMap.range S :=
      h_quot_T.symm.trans (h_quot_eq.trans h_quot_S)
    -- Obtain complements of `range T` and `range S` in the finite-dimensional space `W`.
    obtain ⟨C_T, hC_T⟩ := Submodule.exists_isCompl (LinearMap.range T)
    obtain ⟨C_S, hC_S⟩ := Submodule.exists_isCompl (LinearMap.range S)
    -- By dimension counting, the complements have equal finite rank.
    have h_finrank_range :
        Module.finrank F (LinearMap.range T) = Module.finrank F (LinearMap.range S) :=
      e_range.finrank_eq
    have h_finrank_CT :
        Module.finrank F (LinearMap.range T) + Module.finrank F C_T = Module.finrank F W :=
      Submodule.finrank_add_eq_of_isCompl hC_T
    have h_finrank_CS :
        Module.finrank F (LinearMap.range S) + Module.finrank F C_S = Module.finrank F W :=
      Submodule.finrank_add_eq_of_isCompl hC_S
    have h_finrank_C : Module.finrank F C_T = Module.finrank F C_S := by
      omega
    let e_compl : C_T ≃ₗ[F] C_S := LinearEquiv.ofFinrankEq C_T C_S h_finrank_C
    -- Assemble `E : W ≃ₗ[F] W` across the direct-sum decompositions.
    let e_T : (LinearMap.range T × C_T) ≃ₗ[F] W := Submodule.prodEquivOfIsCompl _ _ hC_T
    let e_S : (LinearMap.range S × C_S) ≃ₗ[F] W := Submodule.prodEquivOfIsCompl _ _ hC_S
    let E : W ≃ₗ[F] W := e_T.symm.trans ((e_range.prodCongr e_compl).trans e_S)
    refine ⟨E, ?_⟩
    ext v
    have h_decomp : e_T.symm (T v) = (⟨T v, ⟨v, rfl⟩⟩, 0) := by
      apply e_T.injective
      rw [e_T.apply_symm_apply]
      simp [e_T]
    have h_apply : E (T v) = (e_range ⟨T v, ⟨v, rfl⟩⟩ : W) := by
      simp [E, h_decomp, e_S]
    have h_quot_symm : h_quot_T.symm ⟨T v, ⟨v, rfl⟩⟩ = Submodule.Quotient.mk v := by
      apply h_quot_T.injective
      rw [h_quot_T.apply_symm_apply]
      rfl
    have h_range_apply : (e_range ⟨T v, ⟨v, rfl⟩⟩ : W) = S v := by
      change ((h_quot_S (h_quot_eq (h_quot_T.symm ⟨T v, ⟨v, rfl⟩⟩))) : W) = S v
      rw [h_quot_symm]
      rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h_apply, h_range_apply]
  · rintro ⟨E, h_eq⟩
    ext v
    simp only [LinearMap.mem_ker, h_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact E.map_eq_zero_iff

end Proposition1

section Proposition2

/--
Proposition 2: Assuming `V` is finite-dimensional (without assuming `W` is
finite-dimensional), two linear maps `S, T : V →ₗ[F] W` have the same range
if and only if there exists an invertible operator `E : V ≃ₗ[F] V` such that
`S = T ∘ E`.
-/
theorem equivalence_right_invertible_iff_range_eq
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    [AddCommGroup W]
    [Module F W]
    (S T : V →ₗ[F] W) :
    LinearMap.range S = LinearMap.range T ↔
      ∃ E : V ≃ₗ[F] V, S = T.comp E.toLinearMap := by
  constructor
  · intro h_range
    -- Choose complements `C_S` of `ker S` and `C_T` of `ker T` in `V`.
    obtain ⟨C_S, hC_S⟩ := Submodule.exists_isCompl (LinearMap.ker S)
    obtain ⟨C_T, hC_T⟩ := Submodule.exists_isCompl (LinearMap.ker T)
    -- Restricting `S` to `C_S` and `T` to `C_T` gives equivalences onto `range S` and `range T`.
    let mk_equiv : ∀ (L : V →ₗ[F] W) (C : Submodule F V), IsCompl (LinearMap.ker L) C →
        C ≃ₗ[F] LinearMap.range L := fun L C hC =>
      LinearEquiv.ofBijective (L.rangeRestrict.comp C.subtype) ⟨by
        intro x y hxy
        have h_sub : L ((x : V) - (y : V)) = 0 := by
          have := congrArg Subtype.val hxy
          simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply,
            Submodule.coe_subtype] at this
          rw [map_sub, this, sub_self]
        have h_mem : (x : V) - (y : V) ∈ LinearMap.ker L ⊓ C :=
          ⟨h_sub, C.sub_mem x.property y.property⟩
        rw [hC.inf_eq_bot] at h_mem
        exact Subtype.ext (sub_eq_zero.mp h_mem), by
        rintro ⟨w, v, rfl⟩
        have h_mem : v ∈ LinearMap.ker L ⊔ C := by
          rw [hC.sup_eq_top]
          trivial
        obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp h_mem
        refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
        simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype]
        rw [← huc, map_add, LinearMap.mem_ker.mp hu, zero_add]⟩
    let f_S : C_S ≃ₗ[F] LinearMap.range S := mk_equiv S C_S hC_S
    let f_T : C_T ≃ₗ[F] LinearMap.range T := mk_equiv T C_T hC_T
    let e_range : LinearMap.range S ≃ₗ[F] LinearMap.range T :=
      LinearEquiv.ofEq (LinearMap.range S) (LinearMap.range T) h_range
    let e_C : C_S ≃ₗ[F] C_T := f_S.trans (e_range.trans f_T.symm)
    -- By the Fundamental Theorem of Linear Maps, `ker S` and `ker T` have equal finite rank.
    have h_finrank_range :
        Module.finrank F (LinearMap.range S) = Module.finrank F (LinearMap.range T) :=
      e_range.finrank_eq
    have h_rank_null_S :
        Module.finrank F (LinearMap.range S) + Module.finrank F (LinearMap.ker S) =
          Module.finrank F V :=
      LinearMap.finrank_range_add_finrank_ker S
    have h_rank_null_T :
        Module.finrank F (LinearMap.range T) + Module.finrank F (LinearMap.ker T) =
          Module.finrank F V :=
      LinearMap.finrank_range_add_finrank_ker T
    have h_finrank_ker :
        Module.finrank F (LinearMap.ker S) = Module.finrank F (LinearMap.ker T) := by
      omega
    let e_ker : LinearMap.ker S ≃ₗ[F] LinearMap.ker T :=
      LinearEquiv.ofFinrankEq (LinearMap.ker S) (LinearMap.ker T) h_finrank_ker
    -- Assemble `E : V ≃ₗ[F] V` across the direct-sum decompositions.
    let e_S : (LinearMap.ker S × C_S) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl _ _ hC_S
    let e_T : (LinearMap.ker T × C_T) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl _ _ hC_T
    let E : V ≃ₗ[F] V := e_S.symm.trans ((e_ker.prodCongr e_C).trans e_T)
    refine ⟨E, ?_⟩
    -- Check `S = T ∘ E` on `ker S` and on `C_S`.
    have h_eq_ker : ∀ u : LinearMap.ker S, S u = T (E u) := by
      intro u
      have h_decomp : e_S.symm (u : V) = (u, 0) := by
        apply e_S.injective
        rw [e_S.apply_symm_apply]
        simp [e_S]
      have h_Eu : E u = (e_ker u : V) := by
        simp [E, h_decomp, e_T]
      rw [h_Eu, LinearMap.mem_ker.mp u.property, LinearMap.mem_ker.mp (e_ker u).property]
    have h_eq_C : ∀ c : C_S, S c = T (E c) := by
      intro c
      have h_decomp : e_S.symm (c : V) = (0, c) := by
        apply e_S.injective
        rw [e_S.apply_symm_apply]
        simp [e_S]
      have h_Ec : E c = (e_C c : V) := by
        simp [E, h_decomp, e_T]
      rw [h_Ec]
      have h_fT_apply : ∀ x : C_T, (f_T x : W) = T x := fun _ => rfl
      have h_fS_apply : ∀ x : C_S, (f_S x : W) = S x := fun _ => rfl
      have h_key : (f_T (e_C c) : W) = (f_S c : W) := by
        simp [e_C, e_range]
      rw [← h_fT_apply (e_C c), h_key, h_fS_apply c]
    ext v
    have h_split : e_S (e_S.symm v) = v := e_S.apply_symm_apply v
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h_split]
    obtain ⟨u, c⟩ := e_S.symm v
    change S ((u : V) + (c : V)) = T (E ((u : V) + (c : V)))
    rw [map_add, map_add, map_add, h_eq_ker u, h_eq_C c]
  · rintro ⟨E, h_eq⟩
    ext w
    simp only [LinearMap.mem_range, h_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨E v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨E.symm v, by simp⟩

end Proposition2

section Proposition3

/--
Proposition 3: Assuming both `V` and `W` are finite-dimensional, there exist
invertible operators `E₁ : V ≃ₗ[F] V` and `E₂ : W ≃ₗ[F] W` such that
`S = E₂ ∘ T ∘ E₁` if and only if `dim ker S = dim ker T`.
-/
theorem equivalence_two_sided_invertible_iff_finrank_ker_eq
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    [AddCommGroup W]
    [Module F W]
    [FiniteDimensional F W]
    (S T : V →ₗ[F] W) :
    (∃ (E₁ : V ≃ₗ[F] V) (E₂ : W ≃ₗ[F] W),
        S = E₂.toLinearMap.comp (T.comp E₁.toLinearMap)) ↔
      Module.finrank F (LinearMap.ker S) = Module.finrank F (LinearMap.ker T) := by
  constructor
  · rintro ⟨E₁, E₂, h_eq⟩
    have h_ker_eq : LinearMap.ker S = (LinearMap.ker T).comap E₁.toLinearMap := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_comap, h_eq,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      exact E₂.map_eq_zero_iff
    have h_equiv : LinearMap.ker S ≃ₗ[F] LinearMap.ker T :=
      (LinearEquiv.ofEq _ _ h_ker_eq).trans (E₁.submoduleMap (LinearMap.ker T) |> fun _ =>
        { toFun := fun x => ⟨E₁ x.val, x.property⟩
          invFun := fun y => ⟨E₁.symm y.val, by simp [y.property]⟩
          left_inv := fun x => Subtype.ext (E₁.symm_apply_apply x.val)
          right_inv := fun y => Subtype.ext (E₁.apply_symm_apply y.val)
          map_add' := fun x y => Subtype.ext (E₁.map_add x.val y.val)
          map_smul' := fun c x => Subtype.ext (E₁.map_smul c x.val) })
    exact h_equiv.finrank_eq
  · intro h_finrank_ker
    -- Construct an invertible `E₁ : V ≃ₗ[F] V` aligning `ker S` with `ker T`.
    obtain ⟨C_S, hC_S⟩ := Submodule.exists_isCompl (LinearMap.ker S)
    obtain ⟨C_T, hC_T⟩ := Submodule.exists_isCompl (LinearMap.ker T)
    have h_finrank_CS :
        Module.finrank F (LinearMap.ker S) + Module.finrank F C_S = Module.finrank F V :=
      Submodule.finrank_add_eq_of_isCompl hC_S
    have h_finrank_CT :
        Module.finrank F (LinearMap.ker T) + Module.finrank F C_T = Module.finrank F V :=
      Submodule.finrank_add_eq_of_isCompl hC_T
    have h_finrank_C : Module.finrank F C_S = Module.finrank F C_T := by
      omega
    let e_ker : LinearMap.ker S ≃ₗ[F] LinearMap.ker T :=
      LinearEquiv.ofFinrankEq (LinearMap.ker S) (LinearMap.ker T) h_finrank_ker
    let e_C : C_S ≃ₗ[F] C_T := LinearEquiv.ofFinrankEq C_S C_T h_finrank_C
    let e_S : (LinearMap.ker S × C_S) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl _ _ hC_S
    let e_T : (LinearMap.ker T × C_T) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl _ _ hC_T
    let E₁ : V ≃ₗ[F] V := e_S.symm.trans ((e_ker.prodCongr e_C).trans e_T)
    -- Then `ker S = ker (T ∘ E₁)`.
    have h_ker_aligned : LinearMap.ker S = LinearMap.ker (T.comp E₁.toLinearMap) := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have h_split : e_S (e_S.symm v) = v := e_S.apply_symm_apply v
      rw [← h_split]
      obtain ⟨u, c⟩ := e_S.symm v
      change S ((u : V) + (c : V)) = 0 ↔ T (E₁ ((u : V) + (c : V))) = 0
      have h_Eu : E₁ u = (e_ker u : V) := by
        have h_d : e_S.symm (u : V) = (u, 0) := by
          apply e_S.injective
          rw [e_S.apply_symm_apply]
          simp [e_S]
        simp [E₁, h_d, e_T]
      have h_Ec : E₁ c = (e_C c : V) := by
        have h_d : e_S.symm (c : V) = (0, c) := by
          apply e_S.injective
          rw [e_S.apply_symm_apply]
          simp [e_S]
        simp [E₁, h_d, e_T]
      rw [map_add, map_add, map_add, LinearMap.mem_ker.mp u.property, zero_add,
        h_Eu, h_Ec, LinearMap.mem_ker.mp (e_ker u).property, zero_add]
      constructor
      · intro hSc
        have hc_ker : (c : V) ∈ LinearMap.ker S := hSc
        have hc_zero : (c : V) = 0 := by
          have h_mem : (c : V) ∈ LinearMap.ker S ⊓ C_S := ⟨hc_ker, c.property⟩
          rw [hC_S.inf_eq_bot] at h_mem
          exact h_mem
        have hc_sub : c = 0 := Subtype.ext hc_zero
        simp [hc_sub]
      · intro hTeCc
        have h_mem : (e_C c : V) ∈ LinearMap.ker T ⊓ C_T := ⟨hTeCc, (e_C c).property⟩
        rw [hC_T.inf_eq_bot] at h_mem
        have h_eCc_zero : e_C c = 0 := Subtype.ext h_mem
        have hc_zero : c = 0 := e_C.injective (by simpa using h_eCc_zero)
        simp [hc_zero]
    -- Apply Proposition 1 to `S` and `T ∘ E₁`.
    obtain ⟨E₂, h_eq⟩ := (equivalence_left_invertible_iff_ker_eq S (T.comp E₁.toLinearMap)).mp
      h_ker_aligned
    exact ⟨E₁, E₂, h_eq⟩

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that there exist distinct nonzero linear maps `S, T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)`
simultaneously satisfying the hypotheses and conclusions of Propositions 1, 2, and 3.
-/
lemma equivalence_under_invertible_operators_witness :
    ∃ (S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (E₁ E₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)),
      S ≠ 0 ∧
      T ≠ 0 ∧
      S ≠ T ∧
      LinearMap.ker S = LinearMap.ker T ∧
      LinearMap.range S = LinearMap.range T ∧
      Module.finrank ℝ (LinearMap.ker S) = Module.finrank ℝ (LinearMap.ker T) ∧
      S = E₂.toLinearMap.comp (T.comp E₁.toLinearMap) := by
  let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then 2 * x 0 else 0
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi, mul_add]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i = 0 <;> simp [hi, mul_left_comm] }
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 0
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i = 0 <;> simp [hi] }
  let E₁ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  let E₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y i => if i = 0 then 2 * y 0 else y i
      invFun := fun y i => if i = 0 then (1 / 2 : ℝ) * y 0 else y i
      left_inv := by
        intro y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      right_inv := by
        intro y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi, mul_add]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i = 0 <;> simp [hi, mul_left_comm] }
  have h_eq : S = E₂.toLinearMap.comp (T.comp E₁.toLinearMap) := by
    ext x i
    by_cases hi : i = 0 <;> simp [S, T, E₁, E₂, hi]
  have h_ker : LinearMap.ker S = LinearMap.ker T := by
    ext x
    simp only [LinearMap.mem_ker, funext_iff, S, T, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.zero_apply]
    constructor
    · intro h i
      have h0 := h 0
      simp only [↓reduceIte] at h0
      by_cases hi : i = 0
      · simp [hi]
        linarith
      · simp [hi]
    · intro h i
      have h0 := h 0
      simp only [↓reduceIte] at h0
      by_cases hi : i = 0
      · simp [hi]
        linarith
      · simp [hi]
  have h_range : LinearMap.range S = LinearMap.range T := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => if i = 0 then 2 * x 0 else 0, ?_⟩
      ext i
      by_cases hi : i = 0 <;> simp [S, T, hi]
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => if i = 0 then (1 / 2 : ℝ) * x 0 else 0, ?_⟩
      ext i
      by_cases hi : i = 0 <;> simp [S, T, hi]
  have h_S_ne : S ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrArg DFunLike.coe h) (fun _ => 1)) 0
    simp [S] at h0
  have h_T_ne : T ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrArg DFunLike.coe h) (fun _ => 1)) 0
    simp [T] at h0
  have h_ST_ne : S ≠ T := by
    intro h
    have h0 := congrFun (congrFun (congrArg DFunLike.coe h) (fun _ => 1)) 0
    simp [S, T] at h0
  exact ⟨S, T, E₁, E₂, h_S_ne, h_T_ne, h_ST_ne, h_ker, h_range,
    congrArg (fun K : Submodule ℝ (Fin 2 → ℝ) => Module.finrank ℝ K) h_ker, h_eq⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_left_invertible_iff_ker_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_left_invertible_iff_ker_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_right_invertible_iff_range_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_right_invertible_iff_range_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_two_sided_invertible_iff_finrank_ker_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_two_sided_invertible_iff_finrank_ker_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.equivalence_under_invertible_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_under_invertible_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
