import CompactRow31
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid PrimeFourthUniversal.Compact.Row31.fits from CompactRow31
namespace FourthKernel.RunStatistics.RunBandRow31
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 31 27808395) 31 18255143
theorem band47:Band 47 9553252 27808395 word:=by
  have E:=pure_band (r:=47) (k:=31) (b:=27808395) (h:=0) (K:=75) base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2; omega⟩ (by decide) (by decide) Grow.upper31
  exact E
theorem band128:Band 128 9553252 27808395 word:=by
  have E:=pure_band (r:=128) (k:=31) (b:=27808395) (h:=0) (K:=75) base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2; omega⟩ (by decide) (by decide) Grow.upper31
  exact E
theorem band192:Band 192 9553254 27808397 word:=by
  have E:=pure_band (r:=192) (k:=31) (b:=27808395) (h:=2) (K:=75) base (by decide) (build 31 27808395) (guard 31 27808395) PrimeFourthUniversal.Compact.Row31.al PrimeFourthUniversal.Compact.Row31.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row31.fits.1,by have z:=PrimeFourthUniversal.Compact.Row31.fits.2; omega⟩ (by decide) (by decide) Grow.upper31
  exact E
#print axioms band47
end FourthKernel.RunStatistics.RunBandRow31
