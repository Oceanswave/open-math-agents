import CompactRow40
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid PrimeFourthUniversal.Compact.Row40.fits from CompactRow40
namespace FourthKernel.RunStatistics.RunBandRow40
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 40 113359891) 40 72845937
theorem band56:Band 56 40513954 113359891 word:=by
  have E:=pure_band (r:=56) (k:=40) (b:=113359891) (h:=0) (K:=75) base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2; omega⟩ (by decide) (by decide) Grow.upper40
  exact E
theorem band137:Band 137 40513954 113359891 word:=by
  have E:=pure_band (r:=137) (k:=40) (b:=113359891) (h:=0) (K:=75) base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2; omega⟩ (by decide) (by decide) Grow.upper40
  exact E
theorem band201:Band 201 40513956 113359893 word:=by
  have E:=pure_band (r:=201) (k:=40) (b:=113359891) (h:=2) (K:=75) base (by decide) (build 40 113359891) (guard 40 113359891) PrimeFourthUniversal.Compact.Row40.al PrimeFourthUniversal.Compact.Row40.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row40.fits.1,by have z:=PrimeFourthUniversal.Compact.Row40.fits.2; omega⟩ (by decide) (by decide) Grow.upper40
  exact E
#print axioms band56
end FourthKernel.RunStatistics.RunBandRow40
