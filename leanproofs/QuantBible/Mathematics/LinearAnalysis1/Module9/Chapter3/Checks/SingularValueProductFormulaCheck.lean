import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.SingularValueProductFormula

/-!
# Verification Companion: SingularValueProductFormula
# Target Module: QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.SingularValueProductFormula
-/

section SingularValueProductFormulaCheck

open QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

#check @norm_det_eq_sqrt_det_adjoint_comp_self
#check @sqrt_det_adjoint_comp_self_eq_prod_singular_values
#check @norm_det_eq_prod_singular_values
#check @singular_value_product_formula_witness

end SingularValueProductFormulaCheck
