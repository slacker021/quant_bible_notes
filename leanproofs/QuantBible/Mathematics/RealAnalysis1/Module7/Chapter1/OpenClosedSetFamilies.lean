import Mathlib

/-!
# Closure of Open and Closed Set Families under Unions and Intersections

Formalization of Propositions 1–4 for open and closed subsets of `ℝ^m` (`EuclideanSpace ℝ (Fin m)`).
-/

namespace QuantBible.RealAnalysis1.Module7.Chapter1

/-- Proposition 1: An arbitrary union of open subsets of `ℝ^m` is open. -/
theorem isOpen_iUnion_euclidean {m : ℕ} {α : Type*} {G : α → Set (EuclideanSpace ℝ (Fin m))}
    (hG : ∀ a, IsOpen (G a)) : IsOpen (⋃ a, G a) := by
  rw [Metric.isOpen_iff]
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨a₀, hxa₀⟩
  rcases (Metric.isOpen_iff.mp (hG a₀)) x hxa₀ with ⟨δ, hδ_pos, hball⟩
  refine ⟨δ, hδ_pos, ?_⟩
  exact hball.trans (Set.subset_iUnion G a₀)

/-- Proposition 2: A finite intersection of open subsets of `ℝ^m` is open. -/
theorem isOpen_biInter_fin_euclidean {m n : ℕ} (G : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (hG : ∀ i, IsOpen (G i)) : IsOpen (⋂ i : Fin n, G i) := by
  by_cases hn : n = 0
  · subst hn
    have h_univ : (⋂ i : Fin 0, G i) = Set.univ := by simp
    rw [h_univ]
    exact isOpen_univ
  · rw [Metric.isOpen_iff]
    intro x hx
    have hxi : ∀ i : Fin n, ∃ δ > 0, Metric.ball x δ ⊆ G i := fun i =>
      (Metric.isOpen_iff.mp (hG i)) x (Set.mem_iInter.mp hx i)
    choose δ hδ_pos hball using hxi
    let s : Finset (Fin n) := Finset.univ
    have hs : s.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let δ₀ : ℝ := s.inf' hs δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs).mpr (fun i _ => hδ_pos i)
    refine ⟨δ₀, hδ₀_pos, ?_⟩
    intro y hy
    refine Set.mem_iInter.mpr fun i => ?_
    have hle : δ₀ ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
    exact hball i (Metric.ball_subset_ball hle hy)

/-- Proposition 3: An arbitrary intersection of closed subsets of `ℝ^m` is closed. -/
theorem isClosed_iInter_euclidean {m : ℕ} {α : Type*} {F : α → Set (EuclideanSpace ℝ (Fin m))}
    (hF : ∀ a, IsClosed (F a)) : IsClosed (⋂ a, F a) := by
  rw [← isOpen_compl_iff, Set.compl_iInter]
  exact isOpen_iUnion_euclidean fun a => (hF a).isOpen_compl

/-- Proposition 4: A finite union of closed subsets of `ℝ^m` is closed. -/
theorem isClosed_biUnion_fin_euclidean {m n : ℕ} (F : Fin n → Set (EuclideanSpace ℝ (Fin m)))
    (hF : ∀ i, IsClosed (F i)) : IsClosed (⋃ i : Fin n, F i) := by
  rw [← isOpen_compl_iff, Set.compl_iUnion]
  exact isOpen_biInter_fin_euclidean (fun i => (F i)ᶜ) fun i => (hF i).isOpen_compl

/-- Non-vacuity witness: concrete family of open balls in `ℝ^1`. -/
example : IsOpen (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (k + 1 : ℝ)) :=
  isOpen_iUnion_euclidean fun _ => Metric.isOpen_ball

/-- Non-vacuity witness: finite intersection of open balls in `ℝ^2`. -/
example : IsOpen (⋂ i : Fin 2, Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (i.val + 1 : ℝ)) :=
  isOpen_biInter_fin_euclidean _ fun _ => Metric.isOpen_ball

/-- Non-vacuity witness: arbitrary intersection of closed balls in `ℝ^1`. -/
example : IsClosed (⋂ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (k + 1 : ℝ)) :=
  isClosed_iInter_euclidean fun _ => Metric.isClosed_closedBall

/-- Non-vacuity witness: finite union of closed balls in `ℝ^2`. -/
example :
    IsClosed (⋃ i : Fin 2, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (i.val + 1 : ℝ)) :=
  isClosed_biUnion_fin_euclidean _ fun _ => Metric.isClosed_closedBall

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isOpen_iUnion_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_iUnion_euclidean

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isOpen_biInter_fin_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_biInter_fin_euclidean

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_iInter_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_iInter_euclidean

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_biUnion_fin_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isClosed_biUnion_fin_euclidean

end QuantBible.RealAnalysis1.Module7.Chapter1
