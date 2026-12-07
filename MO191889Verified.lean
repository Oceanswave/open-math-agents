import FullLargeParameter
import PriorSmallParameters
import PriorExceptionalParameters
import PriorCofactor313
/-! Compose the published reductions and the accepted small cases from @masmt555,
@gitcommit90 and @Kay0k1 with the large-parameter proof. -/
namespace PowerfulEuclid
theorem elkies_goel_minimum : type_of% @OMA.S_mo_191889.main :=
  OMA.R_mo_191889_R1.main PowerfulPrior.small_parameters PowerfulPrior.exceptional_parameters
    (OMA.R_mo_191889_R1_H3_R1.main PowerfulPrior.cofactor313 full_large_parameter)
#print axioms elkies_goel_minimum
#print axioms full_large_parameter
end PowerfulEuclid
