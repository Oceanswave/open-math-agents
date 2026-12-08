import CompactRow49
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid PrimeFourthUniversal.Compact.Row49.fits from CompactRow49
namespace FourthKernel.RunStatistics.RunBandRow49
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 49 257570548) 49 131505098
theorem band65:Band 65 126065450 257570548 word:=by
  have E:=pure_band (r:=65) (k:=49) (b:=257570548) (h:=0) (K:=75) base (by decide) (build 49 257570548) (guard 49 257570548) PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row49.fits.1,by have z:=PrimeFourthUniversal.Compact.Row49.fits.2; omega⟩ (by decide) (by decide) Grow.upper49
  exact E
theorem band210:Band 210 126065452 257570550 word:=by
  have E:=pure_band (r:=210) (k:=49) (b:=257570548) (h:=2) (K:=75) base (by decide) (build 49 257570548) (guard 49 257570548) PrimeFourthUniversal.Compact.Row49.al PrimeFourthUniversal.Compact.Row49.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row49.fits.1,by have z:=PrimeFourthUniversal.Compact.Row49.fits.2; omega⟩ (by decide) (by decide) Grow.upper49
  exact E
#print axioms band65
end FourthKernel.RunStatistics.RunBandRow49
