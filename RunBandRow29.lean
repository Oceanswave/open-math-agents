import CompactRow29
import OverlappingRunBands
open private PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid PrimeFourthUniversal.Compact.Row29.fits from CompactRow29
namespace FourthKernel.RunStatistics.RunBandRow29
open FourthKernel.RunStatistics PrimeFourthUniversal PrimeFourthUniversal.Compact PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput
set_option maxRecDepth 50000
set_option maxHeartbeats 70000000
def word:ℕ:=answerWord (build 29 19087753) 29 12557736
theorem band45:Band 45 6530017 19087753 word:=by
  have E:=pure_band (r:=45) (k:=29) (b:=19087753) (h:=0) (K:=75) base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2; omega⟩ (by decide) (by decide) Grow.upper29
  exact E
theorem band126:Band 126 6530017 19087753 word:=by
  have E:=pure_band (r:=126) (k:=29) (b:=19087753) (h:=0) (K:=75) base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2; omega⟩ (by decide) (by decide) Grow.upper29
  exact E
theorem band190:Band 190 6530019 19087755 word:=by
  have E:=pure_band (r:=190) (k:=29) (b:=19087753) (h:=2) (K:=75) base (by decide) (build 29 19087753) (guard 29 19087753) PrimeFourthUniversal.Compact.Row29.al PrimeFourthUniversal.Compact.Row29.valid (by decide +kernel) (by decide +kernel) ⟨PrimeFourthUniversal.Compact.Row29.fits.1,by have z:=PrimeFourthUniversal.Compact.Row29.fits.2; omega⟩ (by decide) (by decide) Grow.upper29
  exact E
#print axioms band45
end FourthKernel.RunStatistics.RunBandRow29
