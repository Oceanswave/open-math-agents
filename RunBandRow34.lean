import CompactRow34
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid PrimeFourthUniversal.Compact.Row34.fits from CompactRow34
namespace FourthKernel.RunStatistics.RunBandRow34
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 34 46399502) 34 30094820
theorem band50:Band 50 16304682 46399502 word:=by
  have E:=pure_band (r:=50) (k:=34) (b:=46399502) (h:=0) (K:=75) base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2; omega⟩ (by decide) (by decide) Grow.upper34
  exact E
theorem band131:Band 131 16304682 46399502 word:=by
  have E:=pure_band (r:=131) (k:=34) (b:=46399502) (h:=0) (K:=75) base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2; omega⟩ (by decide) (by decide) Grow.upper34
  exact E
theorem band195:Band 195 16304684 46399504 word:=by
  have E:=pure_band (r:=195) (k:=34) (b:=46399502) (h:=2) (K:=75) base (by decide) (build 34 46399502) (guard 34 46399502) PrimeFourthUniversal.Compact.Row34.al PrimeFourthUniversal.Compact.Row34.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row34.fits.1,by have z:=PrimeFourthUniversal.Compact.Row34.fits.2; omega⟩ (by decide) (by decide) Grow.upper34
  exact E
#print axioms band50
end FourthKernel.RunStatistics.RunBandRow34
