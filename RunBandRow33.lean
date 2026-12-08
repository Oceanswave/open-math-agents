import CompactRow33
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid PrimeFourthUniversal.Compact.Row33.fits from CompactRow33
namespace FourthKernel.RunStatistics.RunBandRow33
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 33 39865172) 33 26092045
theorem band49:Band 49 13773127 39865172 word:=by
  have E:=pure_band (r:=49) (k:=33) (b:=39865172) (h:=0) (K:=75) base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2; omega⟩ (by decide) (by decide) Grow.upper33
  exact E
theorem band130:Band 130 13773127 39865172 word:=by
  have E:=pure_band (r:=130) (k:=33) (b:=39865172) (h:=0) (K:=75) base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2; omega⟩ (by decide) (by decide) Grow.upper33
  exact E
theorem band194:Band 194 13773129 39865174 word:=by
  have E:=pure_band (r:=194) (k:=33) (b:=39865172) (h:=2) (K:=75) base (by decide) (build 33 39865172) (guard 33 39865172) PrimeFourthUniversal.Compact.Row33.al PrimeFourthUniversal.Compact.Row33.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row33.fits.1,by have z:=PrimeFourthUniversal.Compact.Row33.fits.2; omega⟩ (by decide) (by decide) Grow.upper33
  exact E
#print axioms band49
end FourthKernel.RunStatistics.RunBandRow33
