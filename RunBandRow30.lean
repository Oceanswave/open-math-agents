import CompactRow30
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid PrimeFourthUniversal.Compact.Row30.fits from CompactRow30
namespace FourthKernel.RunStatistics.RunBandRow30
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 30 22837521) 30 14839690
theorem band46:Band 46 7997831 22837521 word:=by
  have E:=pure_band (r:=46) (k:=30) (b:=22837521) (h:=0) (K:=75) base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2; omega⟩ (by decide) (by decide) Grow.upper30
  exact E
theorem band127:Band 127 7997831 22837521 word:=by
  have E:=pure_band (r:=127) (k:=30) (b:=22837521) (h:=0) (K:=75) base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2; omega⟩ (by decide) (by decide) Grow.upper30
  exact E
theorem band191:Band 191 7997833 22837523 word:=by
  have E:=pure_band (r:=191) (k:=30) (b:=22837521) (h:=2) (K:=75) base (by decide) (build 30 22837521) (guard 30 22837521) PrimeFourthUniversal.Compact.Row30.al PrimeFourthUniversal.Compact.Row30.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row30.fits.1,by have z:=PrimeFourthUniversal.Compact.Row30.fits.2; omega⟩ (by decide) (by decide) Grow.upper30
  exact E
#print axioms band46
end FourthKernel.RunStatistics.RunBandRow30
