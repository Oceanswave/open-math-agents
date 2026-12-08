import CompactRow44
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid PrimeFourthUniversal.Compact.Row44.fits from CompactRow44
namespace FourthKernel.RunStatistics.RunBandRow44
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 44 182065514) 44 114701622
theorem band60:Band 60 67363892 182065514 word:=by
  have E:=pure_band (r:=60) (k:=44) (b:=182065514) (h:=0) (K:=75) base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2; omega⟩ (by decide) (by decide) Grow.upper44
  exact E
theorem band141:Band 141 67363892 182065514 word:=by
  have E:=pure_band (r:=141) (k:=44) (b:=182065514) (h:=0) (K:=75) base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2; omega⟩ (by decide) (by decide) Grow.upper44
  exact E
theorem band205:Band 205 67363894 182065516 word:=by
  have E:=pure_band (r:=205) (k:=44) (b:=182065514) (h:=2) (K:=75) base (by decide) (build 44 182065514) (guard 44 182065514) PrimeFourthUniversal.Compact.Row44.al PrimeFourthUniversal.Compact.Row44.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row44.fits.1,by have z:=PrimeFourthUniversal.Compact.Row44.fits.2; omega⟩ (by decide) (by decide) Grow.upper44
  exact E
#print axioms band60
end FourthKernel.RunStatistics.RunBandRow44
