import CompactRow45
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid PrimeFourthUniversal.Compact.Row45.fits from CompactRow45
namespace FourthKernel.RunStatistics.RunBandRow45
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 45 162771074) 45 85103126
theorem band61:Band 61 77667948 162771074 word:=by
  have E:=pure_band (r:=61) (k:=45) (b:=162771074) (h:=0) (K:=75) base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2; omega⟩ (by decide) (by decide) Grow.upper45
  exact E
theorem band142:Band 142 77667948 162771074 word:=by
  have E:=pure_band (r:=142) (k:=45) (b:=162771074) (h:=0) (K:=75) base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2; omega⟩ (by decide) (by decide) Grow.upper45
  exact E
theorem band206:Band 206 77667950 162771076 word:=by
  have E:=pure_band (r:=206) (k:=45) (b:=162771074) (h:=2) (K:=75) base (by decide) (build 45 162771074) (guard 45 162771074) PrimeFourthUniversal.Compact.Row45.al PrimeFourthUniversal.Compact.Row45.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row45.fits.1,by have z:=PrimeFourthUniversal.Compact.Row45.fits.2; omega⟩ (by decide) (by decide) Grow.upper45
  exact E
#print axioms band61
end FourthKernel.RunStatistics.RunBandRow45
