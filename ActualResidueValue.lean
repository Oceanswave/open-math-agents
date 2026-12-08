import ExceptionFirstMoments
import PrimeFourthResidueCensus
namespace FourthKernel.Moments
open PrimeFourthCover FourthKernel.Tail FourthKernel.ResidueCensus Finset OMA.S_oeis_a121571

theorem cardinal_for_moment (r:ℕ) (hr:r<240):(exceptionIndices r).card=totals[r]!:=by
  classical
  rw [←table_proof r hr]
  unfold missed
  apply congrArg Finset.card
  ext q
  simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq,mem_filter,mem_range]
  constructor
  · intro bad
    have cap:240*q+r≤340250525752:=by by_contra! high;exact bad (NoePrior.upper _ high)
    have hz:240*q+r≠0:=by rintro eq;apply bad;rw [eq];exact ⟨∅,by simp,by simp⟩
    exact ⟨by omega,cap,by omega,bad⟩
  · exact fun h=>h.2.2.2

theorem actual_value (r i v:ℕ) (hr:r<240) (eq:indexMoment r=i)
    (total:240*i+r*totals[r]! = v):valueMoment r=v:=by
  rw [value_moment,eq,cardinal_for_moment r hr,total]
#print axioms actual_value
end FourthKernel.Moments

