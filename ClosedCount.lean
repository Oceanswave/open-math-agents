import CloseMany
import ClosePure
import ClosePaired
import CloseEight

/-! The exact count of positive integers missing below the largest exception. -/
theorem FourthKernel.full_count : OMA.R_oeis_a121571_R1.H3 :=
  OMA.R_oeis_a121571_R1_H3_R1.main FourthKernel.Many FourthKernel.Pure FourthKernel.Paired FourthKernel.Eight
#print axioms FourthKernel.full_count
