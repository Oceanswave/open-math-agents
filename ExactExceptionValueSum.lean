import AllExceptionCardinality
import CompleteResidueMoment
import Residue87MomentSubtotal
namespace FourthKernel.Moments
open FourthKernel.Tail

theorem exact_exception_value_sum:
    ∑x∈allExceptionValues,x=2386687627650683993061:=
  total_from_classes Residue87Subtotal.residues _ Residue87Subtotal.size.1 (by decide +kernel) Residue87Subtotal.subtotal

#print axioms all_exception_population
#print axioms mem_all_exception
#print axioms exact_exception_value_sum
end FourthKernel.Moments

