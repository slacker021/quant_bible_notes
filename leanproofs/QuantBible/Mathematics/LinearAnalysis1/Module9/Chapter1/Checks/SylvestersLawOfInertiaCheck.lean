import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.SylvestersLawOfInertia

/-!
# Verification Check File
# Target: `SylvestersLawOfInertia`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

example
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} (h_pos : 0 < n) (ρ : LinearMap.BilinForm ℝ V) (hρ : ρ.IsSymm)
    (e f : Module.Basis (Fin n) ℝ V) (lam mu : Fin n → ℝ)
    (he : ∀ j k : Fin n, ρ (e j) (e k) = if j = k then lam j else 0)
    (hf : ∀ j k : Fin n, ρ (f j) (f k) = if j = k then mu j else 0) :
    (Finset.univ.filter (fun j : Fin n => 0 < lam j)).card =
        (Finset.univ.filter (fun k : Fin n => 0 < mu k)).card ∧
      (Finset.univ.filter (fun j : Fin n => lam j < 0)).card =
        (Finset.univ.filter (fun k : Fin n => mu k < 0)).card ∧
      (Finset.univ.filter (fun j : Fin n => lam j = 0)).card =
        (Finset.univ.filter (fun k : Fin n => mu k = 0)).card :=
  sylvesters_law_of_inertia h_pos ρ hρ e f lam mu he hf

example :
    ∃ (ρ : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) (e f : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (lam mu : Fin 2 → ℝ),
      ρ.IsSymm ∧
      (∀ j k : Fin 2, ρ (e j) (e k) = if j = k then lam j else 0) ∧
      (∀ j k : Fin 2, ρ (f j) (f k) = if j = k then mu j else 0) ∧
      (Finset.univ.filter (fun j : Fin 2 => 0 < lam j)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 2 => lam j < 0)).card = 1 ∧
      (Finset.univ.filter (fun j : Fin 2 => lam j = 0)).card = 0 :=
  sylvesters_law_of_inertia_witness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.sylvesters_law_of_inertia' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sylvesters_law_of_inertia

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
