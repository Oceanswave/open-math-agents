import CompactRow32
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid PrimeFourthUniversal.Compact.Row32.fits from CompactRow32
namespace FourthKernel.RunStatistics.RunBandRow32
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 32 33589595) 32 21982658
theorem band48:Band 48 11606937 33589595 word:=by
  have E:=pure_band (r:=48) (k:=32) (b:=33589595) (h:=0) (K:=75) base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2; omega⟩ (by decide) (by decide) Grow.upper32
  exact E
theorem band129:Band 129 11606937 33589595 word:=by
  have E:=pure_band (r:=129) (k:=32) (b:=33589595) (h:=0) (K:=75) base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2; omega⟩ (by decide) (by decide) Grow.upper32
  exact E
theorem band193:Band 193 11606939 33589597 word:=by
  have E:=pure_band (r:=193) (k:=32) (b:=33589595) (h:=2) (K:=75) base (by decide) (build 32 33589595) (guard 32 33589595) PrimeFourthUniversal.Compact.Row32.al PrimeFourthUniversal.Compact.Row32.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row32.fits.1,by have z:=PrimeFourthUniversal.Compact.Row32.fits.2; omega⟩ (by decide) (by decide) Grow.upper32
  exact E
#print axioms band48
end FourthKernel.RunStatistics.RunBandRow32
