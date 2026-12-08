import CrossComponentsMoment
namespace FourthKernel.Moments
open FourthKernel.Tail PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows

theorem recover_cross_index {r j k b s w E F G low pop high total:ℕ}
    (row:indexMoment r=b*(b-1)/2-weightedPopulation E b (both j k b))
    (decomp:weightedPopulation E b (both j k b)=weightedPopulation F s (firstPart j s w)+s*ones w (lastPart j k b s w)+weightedPopulation G w (lastPart j k b s w))
    (left:weightedPopulation F s (firstPart j s w)=low)
    (cnt:ones w (lastPart j k b s w)=pop)
    (right:weightedPopulation G w (lastPart j k b s w)=high)
    (value:b*(b-1)/2-(low+s*pop+high)=total):indexMoment r=total:=by
  rw [decomp,left,cnt,right] at row
  exact row.trans value

end FourthKernel.Moments

