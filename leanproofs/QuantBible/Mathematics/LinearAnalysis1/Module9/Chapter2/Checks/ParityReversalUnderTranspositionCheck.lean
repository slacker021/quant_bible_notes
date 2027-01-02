module

import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.ParityReversalUnderTransposition

/-!
# Axiom Checks for Parity Reversal Under Transposition
-/

set_option autoImplicit false

open QuantBible.LinearAnalysis1.Module9.Chapter2

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter2.swap_entries_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms swap_entries_spec

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter2.parity_reversal_under_transposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_reversal_under_transposition

/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter2.parity_reversal_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_reversal_witness
