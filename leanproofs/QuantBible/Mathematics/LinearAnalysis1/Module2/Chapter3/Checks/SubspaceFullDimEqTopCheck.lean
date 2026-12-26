import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.SubspaceFullDimEqTop

/-!
# Audit Check: SubspaceFullDimEqTop
Checks that `subspace_full_dim_eq_top` and `subspace_full_dim_eq_top_witness` compile with exact
expected signatures and depend only on standard Lean axioms.
-/

open QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3

#check (subspace_full_dim_eq_top :
  ∀ {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (U : Submodule 𝔽 V), Module.finrank 𝔽 U = Module.finrank 𝔽 V → U = ⊤)

#check (subspace_full_dim_eq_top_witness :
  ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
    Module.finrank ℝ U = Module.finrank ℝ (Fin 2 → ℝ) ∧
    Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
    U = ⊤)

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subspace_full_dim_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_full_dim_eq_top

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.subspace_full_dim_eq_top_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subspace_full_dim_eq_top_witness
