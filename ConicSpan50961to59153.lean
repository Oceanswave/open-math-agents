import ConicBand3185x32
import ConicBand3217x32
import ConicBand3249x32
import ConicBand3281x32
import ConicBand3313x32
import ConicBand3345x32
import ConicBand3377x32
import ConicBand3409x32
import ConicBand3441x32
import ConicBand3473x32
import ConicBand3505x32
import ConicBand3537x32
import ConicBand3569x32
import ConicBand3601x32
import ConicBand3633x32
import ConicBand3665x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan50961to59153 {b:ℕ} (lo:50961≤b) (hi:b<59153) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h51473 : b<51473
  · exact PrimeQuartic191889.AllSmall.conicRange3185 (by omega) h51473 mod sq allowed size
  by_cases h51985 : b<51985
  · exact PrimeQuartic191889.AllSmall.conicRange3217 (by omega) h51985 mod sq allowed size
  by_cases h52497 : b<52497
  · exact PrimeQuartic191889.AllSmall.conicRange3249 (by omega) h52497 mod sq allowed size
  by_cases h53009 : b<53009
  · exact PrimeQuartic191889.AllSmall.conicRange3281 (by omega) h53009 mod sq allowed size
  by_cases h53521 : b<53521
  · exact PrimeQuartic191889.AllSmall.conicRange3313 (by omega) h53521 mod sq allowed size
  by_cases h54033 : b<54033
  · exact PrimeQuartic191889.AllSmall.conicRange3345 (by omega) h54033 mod sq allowed size
  by_cases h54545 : b<54545
  · exact PrimeQuartic191889.AllSmall.conicRange3377 (by omega) h54545 mod sq allowed size
  by_cases h55057 : b<55057
  · exact PrimeQuartic191889.AllSmall.conicRange3409 (by omega) h55057 mod sq allowed size
  by_cases h55569 : b<55569
  · exact PrimeQuartic191889.AllSmall.conicRange3441 (by omega) h55569 mod sq allowed size
  by_cases h56081 : b<56081
  · exact PrimeQuartic191889.AllSmall.conicRange3473 (by omega) h56081 mod sq allowed size
  by_cases h56593 : b<56593
  · exact PrimeQuartic191889.AllSmall.conicRange3505 (by omega) h56593 mod sq allowed size
  by_cases h57105 : b<57105
  · exact PrimeQuartic191889.AllSmall.conicRange3537 (by omega) h57105 mod sq allowed size
  by_cases h57617 : b<57617
  · exact PrimeQuartic191889.AllSmall.conicRange3569 (by omega) h57617 mod sq allowed size
  by_cases h58129 : b<58129
  · exact PrimeQuartic191889.AllSmall.conicRange3601 (by omega) h58129 mod sq allowed size
  by_cases h58641 : b<58641
  · exact PrimeQuartic191889.AllSmall.conicRange3633 (by omega) h58641 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange3665 (by omega) hi mod sq allowed size
end PowerfulEuclid
