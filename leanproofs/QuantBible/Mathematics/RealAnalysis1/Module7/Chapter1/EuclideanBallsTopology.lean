import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic

/-!
# Topological Classification of Euclidean Balls, Exteriors, and Spheres

Formalization of Real Analysis 1, Module 7, Chapter 1:
* Proposition 1: For `r > 0`, the open ball `B(a; r)` is nonempty and open in `ℝ^m`.
* Proposition 2: For `r > 0`, the exterior set `E(a; r)` is nonempty and open in `ℝ^m`.
* Proposition 3: For `r ≥ 0`, the closed ball `B̄(a; r)` and the sphere `S(a; r)` are
  nonempty and closed in `ℝ^m`.
-/

namespace QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology

/-- The open Euclidean ball centered at `a` of radius `r`. -/
def openBall {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | dist a x < r}

/-- The closed Euclidean ball centered at `a` of radius `r`. -/
def closedBall {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | dist a x ≤ r}

/-- The exterior set of the ball centered at `a` of radius `r`. -/
def exteriorSet {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | r < dist a x}

/-- The Euclidean sphere centered at `a` of radius `r`. -/
def sphereSet {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | dist a x = r}

/-- Helper point obtained by shifting the first coordinate of `a` by `t`. -/
private noncomputable def shiftFirst {m : ℕ} (hm : 1 ≤ m) (a : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  a + EuclideanSpace.single ⟨0, hm⟩ t

private lemma dist_shiftFirst {m : ℕ} (hm : 1 ≤ m) (a : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht : 0 ≤ t) : dist a (shiftFirst hm a t) = t := by
  simp [shiftFirst, dist_eq_norm, PiLp.norm_single, abs_of_nonneg ht]

/-- **Proposition 1 (nonemptiness):** For `r > 0`, `B(a; r)` is nonempty. -/
theorem openBall_nonempty {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    (openBall a r).Nonempty := by
  refine ⟨a, ?_⟩
  simp [openBall, hr]

/-- **Proposition 1 (openness):** For `r > 0`, `B(a; r)` is open in `ℝ^m`. -/
theorem openBall_isOpen {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (_hr : 0 < r) :
    IsOpen (openBall a r) := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hlt : dist a x < r := hx
  refine ⟨r - dist a x, sub_pos.mpr hlt, ?_⟩
  intro y hy
  have hxy : dist x y < r - dist a x := by
    simpa [Metric.mem_ball, dist_comm] using hy
  have htri : dist a y ≤ dist a x + dist x y := dist_triangle a x y
  change dist a y < r
  linarith

/-- **Proposition 2 (nonemptiness):** For `r > 0` and `m ≥ 1`, `E(a; r)` is nonempty. -/
theorem exteriorSet_nonempty {m : ℕ} (hm : 1 ≤ m) (a : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 < r) : (exteriorSet a r).Nonempty := by
  refine ⟨shiftFirst hm a (r + 1), ?_⟩
  change r < dist a (shiftFirst hm a (r + 1))
  rw [dist_shiftFirst hm a (by linarith)]
  linarith

/-- **Proposition 2 (openness):** For `r > 0`, `E(a; r)` is open in `ℝ^m`. -/
theorem exteriorSet_isOpen {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (_hr : 0 < r) :
    IsOpen (exteriorSet a r) := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hgt : r < dist a x := hx
  refine ⟨dist a x - r, sub_pos.mpr hgt, ?_⟩
  intro y hy
  have hxy : dist x y < dist a x - r := by
    simpa [Metric.mem_ball, dist_comm] using hy
  have htri : dist a x ≤ dist a y + dist y x := dist_triangle a y x
  rw [dist_comm y x] at htri
  change r < dist a y
  linarith

/-- **Proposition 3 (closed ball nonemptiness):** For `r ≥ 0`, `B̄(a; r)` is nonempty. -/
theorem closedBall_nonempty {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall a r).Nonempty := by
  refine ⟨a, ?_⟩
  simp [closedBall, hr]

/-- The complement of a singleton `{a}` is open in `ℝ^m`. -/
private lemma compl_singleton_isOpen {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    IsOpen ({a}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := by
  rw [Metric.isOpen_iff]
  intro x hx
  have hne : x ≠ a := hx
  have hpos : 0 < dist a x := dist_pos.mpr hne.symm
  refine ⟨dist a x, hpos, ?_⟩
  intro y hy
  have hxy : dist x y < dist a x := by
    simpa [Metric.mem_ball, dist_comm] using hy
  have htri : dist a x ≤ dist a y + dist y x := dist_triangle a y x
  rw [dist_comm y x] at htri
  have hy_pos : 0 < dist a y := by linarith
  exact (dist_pos.mp hy_pos).symm

/-- **Proposition 3 (closed ball closedness):** For `r ≥ 0`, `B̄(a; r)` is closed in `ℝ^m`. -/
theorem closedBall_isClosed {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (closedBall a r) := by
  rw [← isOpen_compl_iff]
  rcases lt_or_eq_of_le hr with hpos | rfl
  · have hcompl : (closedBall a r)ᶜ = exteriorSet a r := by
      ext x
      simp [closedBall, exteriorSet]
    rw [hcompl]
    exact exteriorSet_isOpen a hpos
  · have hcompl : (closedBall a 0)ᶜ = {a}ᶜ := by
      ext x
      simp [closedBall, dist_le_zero, eq_comm]
    rw [hcompl]
    exact compl_singleton_isOpen a

/-- **Proposition 3 (sphere nonemptiness):** For `r ≥ 0` and `m ≥ 1`, `S(a; r)` is nonempty. -/
theorem sphereSet_nonempty {m : ℕ} (hm : 1 ≤ m) (a : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (hr : 0 ≤ r) : (sphereSet a r).Nonempty := by
  refine ⟨shiftFirst hm a r, ?_⟩
  exact dist_shiftFirst hm a hr

/-- **Proposition 3 (sphere closedness):** For `r ≥ 0`, `S(a; r)` is closed in `ℝ^m`. -/
theorem sphereSet_isClosed {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed (sphereSet a r) := by
  rw [← isOpen_compl_iff]
  rcases lt_or_eq_of_le hr with hpos | rfl
  · have hcompl : (sphereSet a r)ᶜ = openBall a r ∪ exteriorSet a r := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_union, sphereSet, openBall, exteriorSet,
        Set.mem_ofPred_eq]
      exact ne_iff_lt_or_gt
    rw [hcompl]
    exact (openBall_isOpen a hpos).union (exteriorSet_isOpen a hpos)
  · have hcompl : (sphereSet a 0)ᶜ = {a}ᶜ := by
      ext x
      simp [sphereSet, eq_comm]
    rw [hcompl]
    exact compl_singleton_isOpen a

/-- Combined topological classification of Euclidean open balls, exteriors, closed balls,
and spheres in `ℝ^m` (`m ≥ 1`). -/
theorem euclideanBalls_topological_classification {m : ℕ} (hm : 1 ≤ m)
    (a : EuclideanSpace ℝ (Fin m)) :
    (∀ r : ℝ, 0 < r → (openBall a r).Nonempty ∧ IsOpen (openBall a r)) ∧
    (∀ r : ℝ, 0 < r → (exteriorSet a r).Nonempty ∧ IsOpen (exteriorSet a r)) ∧
    (∀ r : ℝ, 0 ≤ r → (closedBall a r).Nonempty ∧ IsClosed (closedBall a r)) ∧
    (∀ r : ℝ, 0 ≤ r → (sphereSet a r).Nonempty ∧ IsClosed (sphereSet a r)) :=
  ⟨fun _ hr => ⟨openBall_nonempty a hr, openBall_isOpen a hr⟩,
   fun _ hr => ⟨exteriorSet_nonempty hm a hr, exteriorSet_isOpen a hr⟩,
   fun _ hr => ⟨closedBall_nonempty a hr, closedBall_isClosed a hr⟩,
   fun _ hr => ⟨sphereSet_nonempty hm a hr, sphereSet_isClosed a hr⟩⟩

/-- Non-vacuity witness on `ℝ^1` centered at `0` with radius `1`. -/
example :
    (openBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
    IsOpen (openBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    (exteriorSet (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
    IsOpen (exteriorSet (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
    IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    (sphereSet (0 : EuclideanSpace ℝ (Fin 1)) 1).Nonempty ∧
    IsClosed (sphereSet (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have h := euclideanBalls_topological_classification (m := 1) le_rfl 0
  exact ⟨(h.1 1 one_pos).1, (h.1 1 one_pos).2,
         (h.2.1 1 one_pos).1, (h.2.1 1 one_pos).2,
         (h.2.2.1 1 zero_le_one).1, (h.2.2.1 1 zero_le_one).2,
         (h.2.2.2 1 zero_le_one).1, (h.2.2.2 1 zero_le_one).2⟩

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology.euclideanBalls_topological_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclideanBalls_topological_classification

end QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology
