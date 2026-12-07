import PriorBoundary
import PriorUpper
import ClosedCount

/-! Combine the merged boundary proof of @maaaakks, the merged upper-bound proof of @psufka and the exact computation of the missing terms. -/
theorem FourthKernel.noe : type_of% @OMA.S_oeis_a121571.main :=
  OMA.R_oeis_a121571_R1.main NoePrior.boundary NoePrior.upper FourthKernel.full_count

#print axioms FourthKernel.noe
