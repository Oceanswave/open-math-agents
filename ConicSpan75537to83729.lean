import ConicBand4721x32
import ConicBand4753x32
import ConicBand4785x32
import ConicBand4817x32
import ConicBand4849x32
import ConicBand4881x32
import ConicBand4913x32
import ConicBand4945x32
import ConicBand4977x32
import ConicBand5009x32
import ConicBand5041x32
import ConicBand5073x32
import ConicBand5105x32
import ConicBand5137x32
import ConicBand5169x32
import ConicBand5201x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan75537to83729 {b:ℕ} (lo:75537≤b) (hi:b<83729) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h76049 : b<76049
  · exact PrimeQuartic191889.AllSmall.conicRange4721 (by omega) h76049 mod sq allowed size
  by_cases h76561 : b<76561
  · exact PrimeQuartic191889.AllSmall.conicRange4753 (by omega) h76561 mod sq allowed size
  by_cases h77073 : b<77073
  · exact PrimeQuartic191889.AllSmall.conicRange4785 (by omega) h77073 mod sq allowed size
  by_cases h77585 : b<77585
  · exact PrimeQuartic191889.AllSmall.conicRange4817 (by omega) h77585 mod sq allowed size
  by_cases h78097 : b<78097
  · exact PrimeQuartic191889.AllSmall.conicRange4849 (by omega) h78097 mod sq allowed size
  by_cases h78609 : b<78609
  · exact PrimeQuartic191889.AllSmall.conicRange4881 (by omega) h78609 mod sq allowed size
  by_cases h79121 : b<79121
  · exact PrimeQuartic191889.AllSmall.conicRange4913 (by omega) h79121 mod sq allowed size
  by_cases h79633 : b<79633
  · exact PrimeQuartic191889.AllSmall.conicRange4945 (by omega) h79633 mod sq allowed size
  by_cases h80145 : b<80145
  · exact PrimeQuartic191889.AllSmall.conicRange4977 (by omega) h80145 mod sq allowed size
  by_cases h80657 : b<80657
  · exact PrimeQuartic191889.AllSmall.conicRange5009 (by omega) h80657 mod sq allowed size
  by_cases h81169 : b<81169
  · exact PrimeQuartic191889.AllSmall.conicRange5041 (by omega) h81169 mod sq allowed size
  by_cases h81681 : b<81681
  · exact PrimeQuartic191889.AllSmall.conicRange5073 (by omega) h81681 mod sq allowed size
  by_cases h82193 : b<82193
  · exact PrimeQuartic191889.AllSmall.conicRange5105 (by omega) h82193 mod sq allowed size
  by_cases h82705 : b<82705
  · exact PrimeQuartic191889.AllSmall.conicRange5137 (by omega) h82705 mod sq allowed size
  by_cases h83217 : b<83217
  · exact PrimeQuartic191889.AllSmall.conicRange5169 (by omega) h83217 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange5201 (by omega) hi mod sq allowed size
end PowerfulEuclid
