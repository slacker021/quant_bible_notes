/-
QuantBible Lean 4 Formalization
Statement: Chapter 6, Statement 6 — Change of Variables Formula for Indefinite Integrals
Source: src/Mathematics/Real Analysis 1/Module 5 - Differentiation/Chapter 6 - Primitives.md (L151-165)
Proof: Proof of Change of Variables Formula for Indefinite Integrals.md
-/

-- Zone 2: Targeted Mathlib imports
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

-- Zone 3: Namespace and Definitions
namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite

/-- `F` is a primitive (antiderivative) of `f` on a set `I ⊆ ℝ`. -/
def IsPrimitiveOn (F f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ u ∈ I, HasDerivAt F (f u) u

/-- `f` admits a primitive on a set `I ⊆ ℝ`. -/
def HasPrimitiveOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ F : ℝ → ℝ, IsPrimitiveOn F f I

-- Zone 4: Helper Lemmas
/-- If `φ ∘ ψ = id` on an open set `I`, and both `ψ` (at `x ∈ I`) and `φ` (at `ψ x`)
are differentiable with derivatives `ψ'` and `φ'`, then `φ' * ψ' = 1`. -/
lemma deriv_mul_inv_deriv_eq_one
    {φ ψ : ℝ → ℝ} {I : Set ℝ} {x φ' ψ' : ℝ}
    (hI : IsOpen I)
    (hx : x ∈ I)
    (hright : ∀ y ∈ I, φ (ψ y) = y)
    (hφ : HasDerivAt φ φ' (ψ x))
    (hψ : HasDerivAt ψ ψ' x) :
    φ' * ψ' = 1 := by
  have hcomp : HasDerivAt (φ ∘ ψ) (φ' * ψ') x := hφ.comp x hψ
  have heq : (φ ∘ ψ) =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (hI.mem_nhds hx) (fun y hy => hright y hy)
  have hid : HasDerivAt (φ ∘ ψ) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq heq
  exact hcomp.unique hid

-- Zone 5: Main Theorems
/-- **First Substitution Rule (Direct Substitution).**
Let `φ : J → I` be differentiable on `J` with derivative `φ'`, and let `F` be a
primitive of `f` on `I`. Then `F ∘ φ` is a primitive of `(f ∘ φ) * φ'` on `J`. -/
theorem first_substitution_rule
    {φ φ' f F : ℝ → ℝ} {J I : Set ℝ}
    (hmaps : Set.MapsTo φ J I)
    (hφ : ∀ t ∈ J, HasDerivAt φ (φ' t) t)
    (hF : IsPrimitiveOn F f I) :
    IsPrimitiveOn (F ∘ φ) (fun t => f (φ t) * φ' t) J := by
  intro t ht
  exact (hF (φ t) (hmaps ht)).comp t (hφ t ht)

/-- Existential form of the First Substitution Rule. -/
theorem first_substitution_rule_exists
    {φ φ' f : ℝ → ℝ} {J I : Set ℝ}
    (hmaps : Set.MapsTo φ J I)
    (hφ : ∀ t ∈ J, HasDerivAt φ (φ' t) t)
    (hf : HasPrimitiveOn f I) :
    HasPrimitiveOn (fun t => f (φ t) * φ' t) J := by
  rcases hf with ⟨F, hF⟩
  exact ⟨F ∘ φ, first_substitution_rule hmaps hφ hF⟩

/-- **Second Substitution Rule (Inverse Substitution).**
Let `φ : J → I` be a bijection with non-vanishing derivative `φ'` on `J`, and let
`ψ : I → J` be its differentiable inverse on an open set `I`. If `G` is a primitive
of `t ↦ f (φ t) * φ' t` on `J`, then `G ∘ ψ` is a primitive of `f` on `I`. -/
theorem second_substitution_rule
    {φ φ' ψ ψ' f G : ℝ → ℝ} {J I : Set ℝ}
    (hI : IsOpen I)
    (hψ_maps : Set.MapsTo ψ I J)
    (hright : ∀ x ∈ I, φ (ψ x) = x)
    (hφ : ∀ t ∈ J, HasDerivAt φ (φ' t) t)
    (_hφ_ne : ∀ t ∈ J, φ' t ≠ 0)
    (hψ : ∀ x ∈ I, HasDerivAt ψ (ψ' x) x)
    (hG : IsPrimitiveOn G (fun t => f (φ t) * φ' t) J) :
    IsPrimitiveOn (G ∘ ψ) f I := by
  intro x hx
  have hcomp : HasDerivAt (G ∘ ψ) ((f (φ (ψ x)) * φ' (ψ x)) * ψ' x) x :=
    (hG (ψ x) (hψ_maps hx)).comp x (hψ x hx)
  have hinv : φ' (ψ x) * ψ' x = 1 :=
    deriv_mul_inv_deriv_eq_one hI hx hright (hφ (ψ x) (hψ_maps hx)) (hψ x hx)
  have heq : (f (φ (ψ x)) * φ' (ψ x)) * ψ' x = f x := by
    rw [hright x hx, mul_assoc, hinv, mul_one]
  exact heq ▸ hcomp

/-- Existential form of the Second Substitution Rule. -/
theorem second_substitution_rule_exists
    {φ φ' ψ ψ' f : ℝ → ℝ} {J I : Set ℝ}
    (hI : IsOpen I)
    (hψ_maps : Set.MapsTo ψ I J)
    (hright : ∀ x ∈ I, φ (ψ x) = x)
    (hφ : ∀ t ∈ J, HasDerivAt φ (φ' t) t)
    (hφ_ne : ∀ t ∈ J, φ' t ≠ 0)
    (hψ : ∀ x ∈ I, HasDerivAt ψ (ψ' x) x)
    (hg : HasPrimitiveOn (fun t => f (φ t) * φ' t) J) :
    HasPrimitiveOn f I := by
  rcases hg with ⟨G, hG⟩
  exact ⟨G ∘ ψ, second_substitution_rule hI hψ_maps hright hφ hφ_ne hψ hG⟩

-- Zone 6: Non-vacuity Witnesses
/-- Non-vacuity witness for `first_substitution_rule`: `φ(t) = t * t`, `f(u) = 1`, `F(u) = u`. -/
theorem nonvacuity_first_substitution :
    IsPrimitiveOn (fun t : ℝ => t * t) (fun t : ℝ => 1 * (t + t)) Set.univ := by
  have hφ : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun s : ℝ => s * s) (t + t) t := by
    intro t _
    have hmul : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    simpa only [one_mul, mul_one] using hmul
  have hF : IsPrimitiveOn (id : ℝ → ℝ) (fun _ : ℝ => (1 : ℝ)) Set.univ := by
    intro u _
    exact hasDerivAt_id u
  exact first_substitution_rule (fun _ _ => Set.mem_univ _) hφ hF

/-- Non-vacuity witness for `second_substitution_rule`: `φ(t) = 2 * t`, `ψ(x) = x / 2`, `f(x) = 1`. -/
theorem nonvacuity_second_substitution :
    IsPrimitiveOn (fun x : ℝ => (2 : ℝ) * (x / 2)) (fun _ : ℝ => (1 : ℝ)) Set.univ := by
  have hφ : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 t := by
    intro t _
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hψ : ∀ x ∈ (Set.univ : Set ℝ), HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
    intro x _
    simpa using (hasDerivAt_id x).div_const (2 : ℝ)
  have hG : IsPrimitiveOn (fun t : ℝ => (2 : ℝ) * t) (fun _ : ℝ => (1 : ℝ) * 2) Set.univ := by
    intro t _
    simpa [one_mul] using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hright : ∀ x ∈ (Set.univ : Set ℝ), (2 : ℝ) * (x / 2) = x := by
    intro x _
    ring
  exact second_substitution_rule
    isOpen_univ
    (fun _ _ => Set.mem_univ _)
    hright
    hφ
    (fun _ _ => by norm_num)
    hψ
    hG

-- Zone 7: End Namespace
end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite
