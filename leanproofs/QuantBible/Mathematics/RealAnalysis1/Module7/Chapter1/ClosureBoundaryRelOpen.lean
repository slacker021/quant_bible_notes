import Mathlib

/-!
# Closedness of Closure and Boundary, and Relative Openness

Formalization of the three propositions from Real Analysis 1, Module 7, Chapter 1:
1. The closure `closureDef E = E ∪ E'` of any subset `E ⊆ ℝ^m` is closed.
2. The boundary `boundaryDef E` satisfies `boundaryDef E = closureDef E ∩ closureDef Eᶜ`
   and is closed.
3. For any open `G ⊆ ℝ^m` and closed `F ⊆ ℝ^m`, `G \ F` is open.
-/

namespace QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen

open Set Metric

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A point `x` is a limit point of `E` in `ℝ^m` if every punctured open ball around `x`
intersects `E`. -/
def IsLimitPoint {m : ℕ} (E : Set (Euc m)) (x : Euc m) : Prop :=
  ∀ r > 0, ((ball x r \ {x}) ∩ E).Nonempty

/-- The set `E'` of all limit points of `E` in `ℝ^m`. -/
def derivedSet {m : ℕ} (E : Set (Euc m)) : Set (Euc m) :=
  {x | IsLimitPoint E x}

/-- Closure defined as `E ∪ E'`, matching Proposition 1 of the source proof. -/
def closureDef {m : ℕ} (E : Set (Euc m)) : Set (Euc m) :=
  E ∪ derivedSet E

/-- Boundary defined via open balls intersecting both `E` and `Eᶜ`,
matching Proposition 2 of the source proof. -/
def boundaryDef {m : ℕ} (E : Set (Euc m)) : Set (Euc m) :=
  {x | ∀ r > 0, (ball x r ∩ E).Nonempty ∧ (ball x r ∩ Eᶜ).Nonempty}

/-- Characterization of `closureDef`: `x ∈ closureDef E` iff every open ball around `x`
intersects `E`. -/
theorem mem_closureDef_iff {m : ℕ} (E : Set (Euc m)) (x : Euc m) :
    x ∈ closureDef E ↔ ∀ r > 0, (ball x r ∩ E).Nonempty := by
  constructor
  · rintro (hxE | hxE') r hr
    · exact ⟨x, mem_ball_self hr, hxE⟩
    · obtain ⟨y, ⟨hyB, _⟩, hyE⟩ := hxE' r hr
      exact ⟨y, hyB, hyE⟩
  · intro h
    by_cases hxE : x ∈ E
    · exact Or.inl hxE
    · right
      intro r hr
      obtain ⟨y, hyB, hyE⟩ := h r hr
      have hyx : y ≠ x := by
        intro heq
        exact hxE (heq ▸ hyE)
      exact ⟨y, ⟨hyB, hyx⟩, hyE⟩

/-- `closureDef E` agrees with Mathlib's `closure E`. -/
theorem closureDef_eq_closure {m : ℕ} (E : Set (Euc m)) :
    closureDef E = closure E := by
  ext x
  rw [mem_closureDef_iff, Metric.mem_closure_iff]
  constructor
  · intro h r hr
    obtain ⟨y, hyB, hyE⟩ := h r hr
    exact ⟨y, hyE, by simpa [dist_comm] using mem_ball.mp hyB⟩
  · intro h r hr
    obtain ⟨y, hyE, hdy⟩ := h r hr
    exact ⟨y, by simpa [dist_comm] using mem_ball.mpr hdy, hyE⟩

/-- Proposition 1: For any subset `E ⊆ ℝ^m`, its closure `closureDef E` is closed. -/
theorem isClosed_closureDef {m : ℕ} (E : Set (Euc m)) :
    IsClosed (closureDef E) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hxE : x ∉ E := fun h => hx (Or.inl h)
  have hxE' : ¬ IsLimitPoint E x := fun h => hx (Or.inr h)
  unfold IsLimitPoint at hxE'
  push Not at hxE'
  obtain ⟨r, hr, hdisj⟩ := hxE'
  have hball_disj : ball x r ∩ E = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzB hzE
    have hzx : z ≠ x := fun heq => hxE (heq ▸ hzE)
    have hmem : z ∈ (ball x r \ {x}) ∩ E := ⟨⟨hzB, hzx⟩, hzE⟩
    rw [hdisj] at hmem
    exact hmem
  refine ⟨r, hr, ?_⟩
  intro y hyB
  change y ∉ closureDef E
  intro hycl
  have hδ : 0 < r - dist x y := sub_pos.mpr (by simpa [dist_comm] using mem_ball.mp hyB)
  have hsub : ball y (r - dist x y) ⊆ ball x r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have htri := dist_triangle z y x
    have hxy : dist y x = dist x y := dist_comm y x
    linarith
  have hball_y_disj : ball y (r - dist x y) ∩ E = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzB hzE
    have hmem : z ∈ ball x r ∩ E := ⟨hsub hzB, hzE⟩
    rw [hball_disj] at hmem
    exact hmem
  obtain ⟨z, hz⟩ := (mem_closureDef_iff E y).mp hycl (r - dist x y) hδ
  rw [hball_y_disj] at hz
  exact hz

/-- Proposition 2 (characterization): `boundaryDef E = closureDef E ∩ closureDef Eᶜ`. -/
theorem boundaryDef_eq_inter_closureDef_compl {m : ℕ} (E : Set (Euc m)) :
    boundaryDef E = closureDef E ∩ closureDef Eᶜ := by
  ext x
  simp only [boundaryDef, mem_ofPred_eq, mem_inter_iff, mem_closureDef_iff]
  constructor
  · intro h
    exact ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2⟩
  · rintro ⟨h1, h2⟩ r hr
    exact ⟨h1 r hr, h2 r hr⟩

/-- Proposition 2: For any subset `E ⊆ ℝ^m`, its boundary `boundaryDef E` is closed. -/
theorem isClosed_boundaryDef {m : ℕ} (E : Set (Euc m)) :
    IsClosed (boundaryDef E) := by
  rw [boundaryDef_eq_inter_closureDef_compl]
  exact (isClosed_closureDef E).inter (isClosed_closureDef Eᶜ)

/-- Proposition 3: If `G ⊆ ℝ^m` is open and `F ⊆ ℝ^m` is closed, then `G \ F` is open. -/
theorem isOpen_sdiff_of_isOpen_isClosed {m : ℕ} {G F : Set (Euc m)}
    (hG : IsOpen G) (hF : IsClosed F) :
    IsOpen (G \ F) := by
  have heq : G \ F = G ∩ Fᶜ := Set.sdiff_eq G F
  rw [heq]
  exact hG.inter hF.isOpen_compl

/-- Non-vacuity witness on `ℝ^1`. -/
example :
    IsClosed (closureDef (ball (0 : Euc 1) 1)) ∧
    IsClosed (boundaryDef (ball (0 : Euc 1) 1)) ∧
    IsOpen (ball (0 : Euc 1) 2 \ closedBall (0 : Euc 1) 1) :=
  ⟨isClosed_closureDef _, isClosed_boundaryDef _,
    isOpen_sdiff_of_isOpen_isClosed isOpen_ball isClosed_closedBall⟩

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen.isClosed_closureDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_closureDef

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen.isClosed_boundaryDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_boundaryDef

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen.isOpen_sdiff_of_isOpen_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_sdiff_of_isOpen_isClosed

end QuantBible.RealAnalysis1.Module7.Chapter1.ClosureBoundaryRelOpen
