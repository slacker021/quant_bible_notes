import Mathlib

/-!
# Algebraic Properties of the Pseudoinverse

Formalization of the proof in:
`src/Mathematics/Linear Analysis 1/Module 6 - Inner Product Spaces/Proofs and Derivations/`
`Chapter 3/Proof of Algebraic Properties of the Pseudoinverse.md`

Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `V` a finite-dimensional inner product space over `𝕜`,
`W` an arbitrary (not necessarily finite-dimensional, except in Part (g)) inner product space
over `𝕜`, and `T : V →ₗ[𝕜] W` a linear map. We define the Moore–Penrose pseudoinverse
`pseudoinverse T : W →ₗ[𝕜] V` and prove parts (a)–(h):
- (a) If `T` is a linear equivalence, then `T† = T⁻¹`.
- (b) `T ∘ₗ T† = P_{range T}`.
- (c) `T† ∘ₗ T = P_{(ker T)ᗮ}`.
- (d) `T = T ∘ₗ P_{(ker T)ᗮ} = P_{range T} ∘ₗ T`.
- (e) `ker T† = (range T)ᗮ` and `range T† = (ker T)ᗮ`.
- (f) `T ∘ₗ T† ∘ₗ T = T` and `T† ∘ₗ T ∘ₗ T† = T†`.
- (g) When `W` is finite-dimensional, `(T†)† = T`.
- (h) For any subspace `U ≤ V`, `P_U† = P_U`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- Orthogonal projection onto a finite-dimensional subspace `U`, viewed as an endomorphism. -/
noncomputable def orthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] : E →ₗ[𝕜] E :=
  U.subtype.comp (Submodule.orthogonalProjection U).toLinearMap

/-- The restriction `S : (ker T)ᗮ →ₗ[𝕜] range T` of `T`. -/
noncomputable def restrictedMap (T : V →ₗ[𝕜] W) :
    (LinearMap.ker T)ᗮ →ₗ[𝕜] LinearMap.range T where
  toFun x := ⟨T x.1, x.1, rfl⟩
  map_add' x y := Subtype.ext (T.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (T.map_smul c x.1)

/-- `restrictedMap T` is bijective, yielding a linear equivalence `(ker T)ᗮ ≃ₗ[𝕜] range T`. -/
noncomputable def restrictedEquiv (T : V →ₗ[𝕜] W) :
    (LinearMap.ker T)ᗮ ≃ₗ[𝕜] LinearMap.range T :=
  LinearEquiv.ofBijective (restrictedMap T) <| by
    constructor
    · intro x y hxy
      have hT : T x.1 = T y.1 := congrArg Subtype.val hxy
      have hker : x.1 - y.1 ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker, map_sub, hT, sub_self]
      have horth : x.1 - y.1 ∈ (LinearMap.ker T)ᗮ :=
        (LinearMap.ker T)ᗮ.sub_mem x.2 y.2
      have hzero : x.1 - y.1 = 0 :=
        inner_self_eq_zero.mp (horth (x.1 - y.1) hker)
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · rintro ⟨w, v, rfl⟩
      have hmem : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := LinearMap.ker T)]
        trivial
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, x, hx, hux⟩
      refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
      change T x = T v
      rw [← hux, map_add, LinearMap.mem_ker.mp hu, zero_add]

/-- The Moore–Penrose pseudoinverse `T† : W →ₗ[𝕜] V`. -/
noncomputable def pseudoinverse (T : V →ₗ[𝕜] W) : W →ₗ[𝕜] V :=
  (LinearMap.ker T)ᗮ.subtype.comp
    ((restrictedEquiv T).symm.toLinearMap.comp
      (Submodule.orthogonalProjection (LinearMap.range T)).toLinearMap)

end Definitions

section Main

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

private lemma orthProj_apply_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] {x : E} (hx : x ∈ U) :
    orthProj U x = x := by
  simp [orthProj, Submodule.orthogonalProjection_mem_subspace_eq_self ⟨x, hx⟩]

private lemma orthProj_apply_of_mem_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] {x : E} (hx : x ∈ Uᗮ) :
    orthProj U x = 0 := by
  simp [orthProj, Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero hx]

private lemma double_orth (U : Submodule 𝕜 V) : Uᗮᗮ = U := by
  apply le_antisymm
  · intro v hv
    have hmem : v ∈ U ⊔ Uᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huv⟩
    have hsub_orth : v - u ∈ Uᗮ := by
      have : v - u = w := by rw [← huv]; abel
      rw [this]; exact hw
    have hle : U ≤ Uᗮᗮ := fun a ha b hb => by
      rw [inner_eq_zero_symm]; exact hb a ha
    have hsub_double : v - u ∈ Uᗮᗮ := Uᗮᗮ.sub_mem hv (hle hu)
    have hzero : v - u = 0 := inner_self_eq_zero.mp (hsub_double (v - u) hsub_orth)
    rw [sub_eq_zero.mp hzero]; exact hu
  · intro u hu w hw
    rw [inner_eq_zero_symm]; exact hw u hu

private lemma double_orth_submodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] : Uᗮᗮ = U := by
  apply le_antisymm
  · intro v hv
    have hmem : v ∈ U ⊔ Uᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huv⟩
    have hsub_orth : v - u ∈ Uᗮ := by
      have : v - u = w := by rw [← huv]; abel
      rw [this]; exact hw
    have hle : U ≤ Uᗮᗮ := fun a ha b hb => by
      rw [inner_eq_zero_symm]; exact hb a ha
    have hsub_double : v - u ∈ Uᗮᗮ := Uᗮᗮ.sub_mem hv (hle hu)
    have hzero : v - u = 0 := inner_self_eq_zero.mp (hsub_double (v - u) hsub_orth)
    rw [sub_eq_zero.mp hzero]; exact hu
  · intro u hu w hw
    rw [inner_eq_zero_symm]; exact hw u hu

/-- **Part (a)**: If `T` is a linear equivalence, then `T† = T⁻¹`. -/
theorem pseudoinverse_of_equiv (e : V ≃ₗ[𝕜] W) :
    pseudoinverse e.toLinearMap = e.symm.toLinearMap := by
  ext w
  have hrange : LinearMap.range e.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr e.surjective
  have hker : LinearMap.ker e.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  have hw_range : w ∈ LinearMap.range e.toLinearMap := by rw [hrange]; trivial
  have hproj : Submodule.orthogonalProjection (LinearMap.range e.toLinearMap) w = ⟨w, hw_range⟩ :=
    Submodule.orthogonalProjection_mem_subspace_eq_self ⟨w, hw_range⟩
  simp only [pseudoinverse, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearMap.coe_coe, hproj, Submodule.coe_subtype]
  apply e.injective
  have happ : restrictedEquiv e.toLinearMap ((restrictedEquiv e.toLinearMap).symm ⟨w, hw_range⟩) =
      ⟨w, hw_range⟩ := LinearEquiv.apply_symm_apply _ _
  have hval := congrArg Subtype.val happ
  rw [e.apply_symm_apply]
  exact hval

/-- **Part (b)**: `T ∘ₗ T† = P_{range T}`. -/
theorem comp_pseudoinverse (T : V →ₗ[𝕜] W) :
    T.comp (pseudoinverse T) = orthProj (LinearMap.range T) := by
  ext w
  simp only [LinearMap.comp_apply, pseudoinverse, orthProj, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe]
  have happ := congrArg Subtype.val
    ((restrictedEquiv T).apply_symm_apply (Submodule.orthogonalProjection (LinearMap.range T) w))
  exact happ

/-- **Part (c)**: `T† ∘ₗ T = P_{(ker T)ᗮ}`. -/
theorem pseudoinverse_comp (T : V →ₗ[𝕜] W) :
    (pseudoinverse T).comp T = orthProj (LinearMap.ker T)ᗮ := by
  ext v
  have hmem : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := LinearMap.ker T)]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, x, hx, hux⟩
  rw [← hux, map_add, map_add]
  have hleft_u : ((pseudoinverse T).comp T) u = 0 := by
    simp [LinearMap.comp_apply, LinearMap.mem_ker.mp hu]
  have hright_u : orthProj (LinearMap.ker T)ᗮ u = 0 := by
    apply orthProj_apply_of_mem_orthogonal
    rw [double_orth]
    exact hu
  have hleft_x : ((pseudoinverse T).comp T) x = x := by
    simp only [LinearMap.comp_apply, pseudoinverse, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe]
    have hproj : Submodule.orthogonalProjection (LinearMap.range T) (T x) = ⟨T x, x, rfl⟩ :=
      Submodule.orthogonalProjection_mem_subspace_eq_self (K := LinearMap.range T) ⟨T x, x, rfl⟩
    rw [hproj]
    have hsymm := (restrictedEquiv T).symm_apply_apply ⟨x, hx⟩
    exact congrArg Subtype.val hsymm
  have hright_x : orthProj (LinearMap.ker T)ᗮ x = x :=
    orthProj_apply_of_mem _ hx
  rw [hleft_u, hright_u, hleft_x, hright_x]

/-- **Part (d1)**: `P_{range T} ∘ₗ T = T`. -/
theorem orthProj_range_comp (T : V →ₗ[𝕜] W) :
    (orthProj (LinearMap.range T)).comp T = T := by
  ext v
  exact orthProj_apply_of_mem (LinearMap.range T) ⟨v, rfl⟩

/-- **Part (d2)**: `T ∘ₗ P_{(ker T)ᗮ} = T`. -/
theorem comp_orthProj_ker_orth (T : V →ₗ[𝕜] W) :
    T.comp (orthProj (LinearMap.ker T)ᗮ) = T := by
  ext v
  have hmem : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := LinearMap.ker T)]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, x, hx, hux⟩
  rw [← hux, map_add, map_add]
  have hproj_u : orthProj (LinearMap.ker T)ᗮ u = 0 := by
    apply orthProj_apply_of_mem_orthogonal
    rw [double_orth]
    exact hu
  have hproj_x : orthProj (LinearMap.ker T)ᗮ x = x :=
    orthProj_apply_of_mem _ hx
  simp [LinearMap.comp_apply, hproj_u, hproj_x, LinearMap.mem_ker.mp hu]

/-- **Part (e1)**: `ker T† = (range T)ᗮ`. -/
theorem ker_pseudoinverse (T : V →ₗ[𝕜] W) :
    LinearMap.ker (pseudoinverse T) = (LinearMap.range T)ᗮ := by
  ext w
  simp only [LinearMap.mem_ker, pseudoinverse, LinearMap.comp_apply, Submodule.coe_subtype,
    ContinuousLinearMap.coe_coe, ZeroMemClass.coe_eq_zero]
  constructor
  · intro h
    have h' : (restrictedEquiv T).symm (Submodule.orthogonalProjection (LinearMap.range T) w) = 0 :=
      Subtype.ext (by simpa using h)
    have hproj : Submodule.orthogonalProjection (LinearMap.range T) w = 0 :=
      (restrictedEquiv T).symm.injective (by simpa using h')
    exact (Submodule.orthogonalProjection_eq_zero_iff (K := LinearMap.range T)).mp hproj
  · intro hw
    have hproj : Submodule.orthogonalProjection (LinearMap.range T) w = 0 :=
      (Submodule.orthogonalProjection_eq_zero_iff (K := LinearMap.range T)).mpr hw
    simp [hproj]

/-- **Part (e2)**: `range T† = (ker T)ᗮ`. -/
theorem range_pseudoinverse (T : V →ₗ[𝕜] W) :
    LinearMap.range (pseudoinverse T) = (LinearMap.ker T)ᗮ := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ((restrictedEquiv T).symm (Submodule.orthogonalProjection (LinearMap.range T) w)).2
  · intro hv
    refine ⟨T v, ?_⟩
    have h := LinearMap.congr_fun (pseudoinverse_comp T) v
    rw [LinearMap.comp_apply, orthProj_apply_of_mem _ hv] at h
    exact h

/-- **Part (f1)**: `T ∘ₗ T† ∘ₗ T = T`. -/
theorem comp_pseudoinverse_comp (T : V →ₗ[𝕜] W) :
    T.comp ((pseudoinverse T).comp T) = T := by
  rw [← LinearMap.comp_assoc, comp_pseudoinverse, orthProj_range_comp]

/-- **Part (f2)**: `T† ∘ₗ T ∘ₗ T† = T†`. -/
theorem pseudoinverse_comp_pseudoinverse (T : V →ₗ[𝕜] W) :
    (pseudoinverse T).comp (T.comp (pseudoinverse T)) = pseudoinverse T := by
  ext w
  rw [← LinearMap.comp_assoc, pseudoinverse_comp, LinearMap.comp_apply]
  have hmem : pseudoinverse T w ∈ (LinearMap.ker T)ᗮ := by
    rw [← range_pseudoinverse]
    exact ⟨w, rfl⟩
  exact orthProj_apply_of_mem (LinearMap.ker T)ᗮ hmem

/-- **Part (g)**: When `W` is finite-dimensional, `(T†)† = T`. -/
theorem pseudoinverse_pseudoinverse [FiniteDimensional 𝕜 W] (T : V →ₗ[𝕜] W) :
    pseudoinverse (pseudoinverse T) = T := by
  ext v
  have hmem : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := LinearMap.ker T)]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, x, hx, hux⟩
  rw [← hux, map_add, map_add]
  have hu_eq : pseudoinverse (pseudoinverse T) u = 0 := by
    rw [← LinearMap.mem_ker, ker_pseudoinverse, range_pseudoinverse, double_orth]
    exact hu
  have hx_eq : pseudoinverse (pseudoinverse T) x = T x := by
    have hx_id : pseudoinverse T (T x) = x := by
      have h := LinearMap.congr_fun (pseudoinverse_comp T) x
      rw [LinearMap.comp_apply, orthProj_apply_of_mem _ hx] at h
      exact h
    have hTx_mem : T x ∈ (LinearMap.ker (pseudoinverse T))ᗮ := by
      rw [ker_pseudoinverse, double_orth_submodule]
      exact ⟨x, rfl⟩
    have h := LinearMap.congr_fun (pseudoinverse_comp (pseudoinverse T)) (T x)
    rw [LinearMap.comp_apply, hx_id, orthProj_apply_of_mem _ hTx_mem] at h
    exact h
  rw [hu_eq, hx_eq, LinearMap.mem_ker.mp hu]

/-- **Part (h)**: For any subspace `U ≤ V`, `P_U† = P_U`. -/
theorem pseudoinverse_orthProj (U : Submodule 𝕜 V) :
    pseudoinverse (orthProj U) = orthProj U := by
  ext v
  have hrange : LinearMap.range (orthProj U) = U := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (Submodule.orthogonalProjection U y).2
    · intro hx
      exact ⟨x, orthProj_apply_of_mem U hx⟩
  have hker : LinearMap.ker (orthProj U) = Uᗮ := by
    ext x
    simp only [LinearMap.mem_ker, orthProj, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, ZeroMemClass.coe_eq_zero]
    exact Submodule.orthogonalProjection_eq_zero_iff
  have hker_orth : (LinearMap.ker (orthProj U))ᗮ = U := by
    rw [hker, double_orth]
  have hmem_v : v ∈ U ⊔ Uᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
    trivial
  rcases Submodule.mem_sup.mp hmem_v with ⟨u, hu, w, hw, huw⟩
  rw [← huw, map_add, map_add]
  have hw1 : orthProj U w = 0 := orthProj_apply_of_mem_orthogonal U hw
  have hw2 : pseudoinverse (orthProj U) w = 0 := by
    rw [← LinearMap.mem_ker, ker_pseudoinverse, hrange]
    exact hw
  have hu1 : orthProj U u = u := orthProj_apply_of_mem U hu
  have hu2 : pseudoinverse (orthProj U) u = u := by
    have hmem_range_u : u ∈ LinearMap.range (orthProj U) := by
      rw [hrange]; exact hu
    have h2u := LinearMap.congr_fun (comp_pseudoinverse (orthProj U)) u
    rw [LinearMap.comp_apply, orthProj_apply_of_mem _ hmem_range_u] at h2u
    have hmem_ker_orth_u : pseudoinverse (orthProj U) u ∈ U := by
      have hmem : pseudoinverse (orthProj U) u ∈ LinearMap.range (pseudoinverse (orthProj U)) :=
        ⟨u, rfl⟩
      rw [range_pseudoinverse, hker_orth] at hmem
      exact hmem
    have hP_id_u : orthProj U (pseudoinverse (orthProj U) u) = pseudoinverse (orthProj U) u :=
      orthProj_apply_of_mem U hmem_ker_orth_u
    rw [← hP_id_u, h2u]
  rw [hw1, hw2, hu1, hu2]

end Main

section NonVacuity

/-- Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using `orthProj U`
for `U = span {e₀}` alongside `LinearEquiv.refl`. -/
theorem non_vacuity_witness :
    ∃ (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧
      pseudoinverse (orthProj U) = orthProj U ∧
      pseudoinverse (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap =
        (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).symm.toLinearMap := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e0}
  refine ⟨U, ?_, ?_, pseudoinverse_orthProj U, pseudoinverse_of_equiv _⟩
  · intro hbot
    have he0 : e0 ∈ U := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at he0
    have h0 : e0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun x => x 0) he0
    simp [e0] at h0
  · intro htop
    have he1 : e1 ∈ U := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
    have h1 : (c • e0) 1 = e1 1 := congrArg (fun x => x 1) hc
    simp [e0, e1] at h1

end NonVacuity

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.AlgebraicPropertiesOfPseudoinverse
