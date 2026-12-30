-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 1
# Target: Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator
# Markdown Proof: [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent
  Operator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024,
  Theorem 8.20 (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized to any scalar field `F`. The basis condition (c) states that for every
  `k : Fin (Module.finrank F V)`, `N (b k) ∈ Submodule.span F (b '' { j | j < k })`,
  which for `k = 0` reduces to `N (b 0) = 0` since the image of the empty set spans `⊥`.
  Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a nilpotent operator on a nontrivial vector space has a nonzero kernel.
-/
private lemma ker_ne_bot_of_isNilpotent
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [Nontrivial V]
    (N : Module.End F V)
    (h_nilp : IsNilpotent N) :
    LinearMap.ker N ≠ ⊥ := by
  classical
  rcases h_nilp with ⟨m, hm⟩
  have h_exists : ∃ k : ℕ, N ^ k = 0 := ⟨m, hm⟩
  set r := Nat.find h_exists
  have hr_zero : N ^ r = 0 := Nat.find_spec h_exists
  have hr_pos : 0 < r := by
    by_contra h_not
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hr_zero
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h_app := congrArg (fun f : Module.End F V => f v) hr_zero
    exact hv h_app
  have hr_prev_ne : N ^ (r - 1) ≠ 0 := Nat.find_min h_exists (Nat.sub_lt hr_pos Nat.one_pos)
  have h_exists_v : ∃ v : V, (N ^ (r - 1)) v ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hr_prev_ne
    ext v
    exact h_all v
  rcases h_exists_v with ⟨v, hv⟩
  intro h_bot
  have h_mem : (N ^ (r - 1)) v ∈ LinearMap.ker N := by
    rw [LinearMap.mem_ker]
    have h_eq : N ((N ^ (r - 1)) v) = (N ^ r) v := by
      have hr_succ : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
      calc
        N ((N ^ (r - 1)) v) = (N ^ ((r - 1) + 1)) v := by
          rw [pow_succ', mul_apply_eq_comp]
        _ = (N ^ r) v := by rw [← hr_succ]
    rw [h_eq, hr_zero]
    rfl
  rw [h_bot, Submodule.mem_bot] at h_mem
  exact hv h_mem

/--
Constructs a finite basis satisfying the strictly triangular flag condition
for any nilpotent endomorphism, by induction on the dimension bound.
-/
private lemma exists_flag_basis_aux :
    ∀ (n : ℕ) {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (N : Module.End F V),
        IsNilpotent N →
        ∃ b : Module.Basis (Fin n) F V,
          ∀ k : Fin n, N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k }) := by
  intro n
  induction n with
  | zero =>
    intro F V _ _ _ _ h_dim N _
    have : Subsingleton V := Module.finrank_zero_iff.mp h_dim
    let b : Module.Basis (Fin 0) F V := Module.Basis.empty V
    refine ⟨b, ?_⟩
    intro k
    exact Fin.elim0 k
  | succ n ih =>
    intro F V _ _ _ _ h_dim N h_nilp
    -- Milestone 1: A nontrivial space with a nilpotent operator has a nonzero kernel.
    have : Nontrivial V := by
      have h_pos : 0 < Module.finrank F V := by omega
      exact Module.nontrivial_of_finrank_pos h_pos
    have h_ker_ne : LinearMap.ker N ≠ ⊥ := ker_ne_bot_of_isNilpotent N h_nilp
    -- Milestone 2: Pick a single nonzero vector w ∈ ker N and form the 1-dimensional span W.
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ker_ne
    let W : Submodule F V := Submodule.span F {w}
    have h_W_le_ker : W ≤ LinearMap.ker N := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hw_mem
    have h_W_dim : Module.finrank F W = 1 := finrank_span_singleton hw_ne
    -- Milestone 3: Pass to the quotient V ⧸ W, which has dimension n and induced nilpotent Nbar.
    have h_q_dim : Module.finrank F (V ⧸ W) = n := by
      have h_sum := Submodule.finrank_quotient_add_finrank W
      omega
    have h_W_inv : ∀ x ∈ W, N x ∈ W := by
      intro x hx
      have hx_ker : x ∈ LinearMap.ker N := h_W_le_ker hx
      rw [LinearMap.mem_ker.mp hx_ker]
      exact W.zero_mem
    let Nbar : Module.End F (V ⧸ W) := Submodule.mapQ W W N h_W_inv
    have h_Nbar_nilp : IsNilpotent Nbar := by
      rcases h_nilp with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      ext v
      have h_pow : ∀ k : ℕ, (Nbar ^ k) (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk ((N ^ k) v) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp, ihk, pow_succ', mul_apply_eq_comp]
          rfl
      change (Nbar ^ m) (Submodule.Quotient.mk v) = 0
      rw [h_pow m, hm]
      rfl
    -- Milestone 4: Apply the induction hypothesis to Nbar on V ⧸ W.
    obtain ⟨bbar, hbbar⟩ := ih h_q_dim Nbar h_Nbar_nilp
    -- Milestone 5: Lift bbar to V and prepend w to obtain a basis of V.
    have h_lift : ∀ i : Fin n, ∃ v : V, Submodule.Quotient.mk v = bbar i :=
      fun i => Submodule.Quotient.mk_surjective W (bbar i)
    choose u hu using h_lift
    let f : Fin (n + 1) → V := Fin.cons w u
    have h_indep : LinearIndependent F f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h_mk : ∑ i : Fin n, g i.succ • bbar i = 0 := by
        have h_sum : g 0 • w + ∑ i : Fin n, g i.succ • u i = 0 := by
          simpa [f, Fin.sum_univ_succ] using hg
        have h_q : (Submodule.Quotient.mk (g 0 • w + ∑ i : Fin n, g i.succ • u i) : V ⧸ W) = 0 := by
          rw [h_sum]
          rfl
        have h_w_zero : (Submodule.Quotient.mk w : V ⧸ W) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.subset_span (Set.mem_singleton w)
        calc
          ∑ i : Fin n, g i.succ • bbar i
              = ∑ i : Fin n, g i.succ • (Submodule.Quotient.mk (u i) : V ⧸ W) := by
                simp_rw [hu]
          _ = g 0 • (Submodule.Quotient.mk w : V ⧸ W) +
                ∑ i : Fin n, g i.succ • (Submodule.Quotient.mk (u i) : V ⧸ W) := by
                rw [h_w_zero, smul_zero, zero_add]
          _ = (Submodule.Quotient.mk (g 0 • w + ∑ i : Fin n, g i.succ • u i) : V ⧸ W) := by
                change W.mkQ (g 0 • w) + ∑ i : Fin n, g i.succ • W.mkQ (u i) =
                  W.mkQ (g 0 • w + ∑ i : Fin n, g i.succ • u i)
                rw [map_add, map_sum]
                simp_rw [map_smul]
          _ = 0 := h_q
      have h_succ : ∀ i : Fin n, g i.succ = 0 :=
        Fintype.linearIndependent_iff.mp bbar.linearIndependent (fun i => g i.succ) h_mk
      have h_zero : g 0 = 0 := by
        have h_sum : g 0 • w + ∑ i : Fin n, g i.succ • u i = 0 := by
          simpa [f, Fin.sum_univ_succ] using hg
        simp [h_succ] at h_sum
        exact h_sum.resolve_right hw_ne
      intro k
      refine Fin.cases ?_ ?_ k
      · exact h_zero
      · exact h_succ
    let b : Module.Basis (Fin (n + 1)) F V :=
      basisOfLinearIndependentOfCardEqFinrank h_indep (by rw [Fintype.card_fin, h_dim])
    refine ⟨b, ?_⟩
    have hb_apply : ∀ k : Fin (n + 1), b k = f k := by
      intro k
      simp [b]
    intro k
    refine Fin.cases ?_ ?_ k
    · rw [hb_apply 0]
      change N w ∈ _
      rw [LinearMap.mem_ker.mp hw_mem]
      exact Submodule.zero_mem _
    · intro i
      rw [hb_apply i.succ]
      change N (u i) ∈ Submodule.span F (b '' { j : Fin (n + 1) | j < i.succ })
      have h_Nbar_i : Nbar (bbar i) ∈ Submodule.span F (bbar '' { j : Fin n | j < i }) := hbbar i
      rw [← hu i] at h_Nbar_i
      change Submodule.Quotient.mk (N (u i)) ∈
        Submodule.span F (bbar '' { j : Fin n | j < i }) at h_Nbar_i
      rw [Finsupp.mem_span_image_iff_linearCombination] at h_Nbar_i
      rcases h_Nbar_i with ⟨l, hl_supp, hl_sum⟩
      have h_diff_mem : N (u i) - ∑ j : Fin n, l j • u j ∈ W := by
        rw [← Submodule.Quotient.mk_eq_zero]
        have h_eq : (Submodule.Quotient.mk (∑ j : Fin n, l j • u j) : V ⧸ W) =
            ∑ j : Fin n, l j • bbar j := by
          change W.mkQ (∑ j : Fin n, l j • u j) = ∑ j : Fin n, l j • bbar j
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_smul]
          exact congrArg (l j • ·) (hu j)
        rw [Submodule.Quotient.mk_sub, h_eq, sub_eq_zero]
        rw [← hl_sum, Finsupp.linearCombination_apply]
        symm
        exact (Finsupp.sum_fintype l (fun j a => a • bbar j) (fun j => zero_smul F (bbar j))).symm
      rw [Submodule.mem_span_singleton] at h_diff_mem
      rcases h_diff_mem with ⟨a, ha⟩
      have h_decomp : N (u i) = a • b 0 + ∑ j : Fin n, l j • b j.succ := by
        have hb0 : b 0 = w := by simp [hb_apply, f]
        have hbs : ∀ j : Fin n, b j.succ = u j := by intro j; simp [hb_apply, f]
        rw [hb0, ha]
        simp_rw [hbs]
        abel
      rw [h_decomp]
      apply Submodule.add_mem
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        exact ⟨0, Fin.succ_pos i, rfl⟩
      · apply Submodule.sum_mem
        intro j _
        by_cases hj : j < i
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, rfl⟩
        · have hlj : l j = 0 := by
            by_contra hne
            have h_mem_supp : j ∈ l.support := Finsupp.mem_support_iff.mpr hne
            exact hj (hl_supp h_mem_supp)
          simp [hlj]

-- Zone 5: Primary Target Theorem
/--
Establishes the equivalence among nilpotency of a linear operator `N` on a
finite-dimensional nonzero vector space `V`, existence of a basis in which the
matrix of `N` is strictly upper triangular, and existence of a basis satisfying
the strictly triangular span flag condition.
-/
theorem strictly_upper_triangular_nilpotent_tfae
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (N : Module.End F V)
    (h_dim_pos : 0 < Module.finrank F V) :
    (IsNilpotent N ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ j r : Fin (Module.finrank F V), r ≤ j → LinearMap.toMatrix b b N j r = 0) ∧
    ((∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ j r : Fin (Module.finrank F V), r ≤ j → LinearMap.toMatrix b b N j r = 0) ↔
      ∃ b : Module.Basis (Fin (Module.finrank F V)) F V,
        ∀ k : Fin (Module.finrank F V),
          N (b k) ∈ Submodule.span F (b '' { j : Fin (Module.finrank F V) | j < k })) := by
  have _ := h_dim_pos
  set n := Module.finrank F V
  -- Milestone 1: (a) → (c) via the inductive flag-basis construction.
  have h_a_to_c : IsNilpotent N →
      ∃ b : Module.Basis (Fin n) F V,
        ∀ k : Fin n, N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k }) :=
    fun h_nilp => exists_flag_basis_aux n rfl N h_nilp
  -- Milestone 2: (b) → (c) by expanding N (b k) in the basis b and dropping zero entries.
  have h_b_to_c :
      (∃ b : Module.Basis (Fin n) F V,
        ∀ j r : Fin n, r ≤ j → LinearMap.toMatrix b b N j r = 0) →
      ∃ b : Module.Basis (Fin n) F V,
        ∀ k : Fin n, N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k }) := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun k => ?_⟩
    have h_expand : N (b k) = ∑ j : Fin n, LinearMap.toMatrix b b N j k • b j := by
      have := b.sum_repr (N (b k))
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      simp [LinearMap.toMatrix_apply]
    rw [h_expand]
    apply Submodule.sum_mem
    intro j _
    by_cases hjk : j < k
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨j, hjk, rfl⟩
    · have hkj : k ≤ j := le_of_not_gt hjk
      rw [hb j k hkj, zero_smul]
      exact Submodule.zero_mem _
  -- Milestone 3: (c) → (b) by vanishing of coordinates at indices j ≥ k.
  have h_c_to_b :
      (∃ b : Module.Basis (Fin n) F V,
        ∀ k : Fin n, N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k })) →
      ∃ b : Module.Basis (Fin n) F V,
        ∀ j r : Fin n, r ≤ j → LinearMap.toMatrix b b N j r = 0 := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun j r hrj => ?_⟩
    have h_mem : N (b r) ∈ Submodule.span F (b '' { i : Fin n | i < r }) := hb r
    have h_repr : b.repr (N (b r)) j = 0 := by
      have h_ind : ∀ x ∈ Submodule.span F (b '' { i : Fin n | i < r }), b.repr x j = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨i, hi, rfl⟩
          have h_ne : i ≠ j := ne_of_lt (lt_of_lt_of_le hi hrj)
          simp [Module.Basis.repr_self, h_ne]
        | zero => simp
        | add y z _ _ ihy ihz => simp [ihy, ihz]
        | smul a y _ ihy => simp [ihy]
      exact h_ind (N (b r)) h_mem
    simpa [LinearMap.toMatrix_apply] using h_repr
  -- Milestone 4: (c) → (a) by induction on the exponent m.
  have h_c_to_a :
      (∃ b : Module.Basis (Fin n) F V,
        ∀ k : Fin n, N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k })) →
      IsNilpotent N := by
    rintro ⟨b, hb⟩
    have h_pow_vanish : ∀ m : ℕ, ∀ k : Fin n, k.val < m → (N ^ m) (b k) = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        exact absurd hk (Nat.not_lt_zero _)
      | succ m ih =>
        intro k hk
        by_cases h_lt : k.val < m
        · rw [pow_succ', mul_apply_eq_comp, ih k h_lt, map_zero]
        · have h_mem : N (b k) ∈ Submodule.span F (b '' { j : Fin n | j < k }) := hb k
          rw [pow_succ, mul_apply_eq_comp]
          have h_ind : ∀ x ∈ Submodule.span F (b '' { j : Fin n | j < k }), (N ^ m) x = 0 := by
            intro x hx
            induction hx using Submodule.span_induction with
            | mem y hy =>
              rcases hy with ⟨j, hj, rfl⟩
              have hj_lt : j.val < m := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp hk)
              exact ih j hj_lt
            | zero => simp
            | add y z _ _ ihy ihz => rw [map_add, ihy, ihz, add_zero]
            | smul a y _ ihy => rw [map_smul, ihy, smul_zero]
          exact h_ind (N (b k)) h_mem
    refine ⟨n, ?_⟩
    apply b.ext
    intro k
    simpa using h_pow_vanish n k k.isLt
  exact ⟨⟨fun ha => h_c_to_b (h_a_to_c ha), fun hb => h_c_to_a (h_b_to_c hb)⟩, ⟨h_b_to_c, h_c_to_b⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses and all three equivalent conditions of
`strictly_upper_triangular_nilpotent_tfae` are simultaneously satisfied by the
nonzero shift operator `N(x₀, x₁) = (x₁, 0)` on `Fin 2 → ℝ`.
-/
lemma strictly_upper_triangular_nilpotent_tfae_witness :
    ∃ (N : Module.End ℝ (Fin 2 → ℝ)),
      0 < Module.finrank ℝ (Fin 2 → ℝ) ∧
      N ≠ 0 ∧
      IsNilpotent N ∧
      (∃ b : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ),
        ∀ j r : Fin (Module.finrank ℝ (Fin 2 → ℝ)), r ≤ j → LinearMap.toMatrix b b N j r = 0) := by
  let N : Module.End ℝ (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 1, 0]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  have h_dim_pos : 0 < Module.finrank ℝ (Fin 2 → ℝ) := by
    norm_num [Module.finrank_fin_fun]
  have h_ne : N ≠ 0 := by
    intro h_zero
    have h := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![0, 1] 0) h_zero
    norm_num [N] at h
  have h_nilp : IsNilpotent N := by
    refine ⟨2, ?_⟩
    ext v i
    fin_cases i <;> simp [N, pow_two]
  have h_mat := (strictly_upper_triangular_nilpotent_tfae N h_dim_pos).1.mp h_nilp
  exact ⟨N, h_dim_pos, h_ne, h_nilp, h_mat⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.strictly_upper_triangular_nilpotent_tfae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictly_upper_triangular_nilpotent_tfae

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.strictly_upper_triangular_nilpotent_tfae_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strictly_upper_triangular_nilpotent_tfae_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1
