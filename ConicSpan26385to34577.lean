import ConicBand1649x32
import ConicBand1681x32
import ConicBand1713x32
import ConicBand1745x32
import ConicBand1777x32
import ConicBand1809x32
import ConicBand1841x32
import ConicBand1873x32
import ConicBand1905x32
import ConicBand1937x32
import ConicBand1969x32
import ConicBand2001x32
import ConicBand2033x32
import ConicBand2065x32
import ConicBand2097x32
import ConicBand2129x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan26385to34577 {b:ℕ} (lo:26385≤b) (hi:b<34577) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h26897 : b<26897
  · exact PrimeQuartic191889.AllSmall.conicRange1649 (by omega) h26897 mod sq allowed size
  by_cases h27409 : b<27409
  · exact PrimeQuartic191889.AllSmall.conicRange1681 (by omega) h27409 mod sq allowed size
  by_cases h27921 : b<27921
  · exact PrimeQuartic191889.AllSmall.conicRange1713 (by omega) h27921 mod sq allowed size
  by_cases h28433 : b<28433
  · exact PrimeQuartic191889.AllSmall.conicRange1745 (by omega) h28433 mod sq allowed size
  by_cases h28945 : b<28945
  · exact PrimeQuartic191889.AllSmall.conicRange1777 (by omega) h28945 mod sq allowed size
  by_cases h29457 : b<29457
  · exact PrimeQuartic191889.AllSmall.conicRange1809 (by omega) h29457 mod sq allowed size
  by_cases h29969 : b<29969
  · exact PrimeQuartic191889.AllSmall.conicRange1841 (by omega) h29969 mod sq allowed size
  by_cases h30481 : b<30481
  · exact PrimeQuartic191889.AllSmall.conicRange1873 (by omega) h30481 mod sq allowed size
  by_cases h30993 : b<30993
  · exact PrimeQuartic191889.AllSmall.conicRange1905 (by omega) h30993 mod sq allowed size
  by_cases h31505 : b<31505
  · exact PrimeQuartic191889.AllSmall.conicRange1937 (by omega) h31505 mod sq allowed size
  by_cases h32017 : b<32017
  · exact PrimeQuartic191889.AllSmall.conicRange1969 (by omega) h32017 mod sq allowed size
  by_cases h32529 : b<32529
  · exact PrimeQuartic191889.AllSmall.conicRange2001 (by omega) h32529 mod sq allowed size
  by_cases h33041 : b<33041
  · exact PrimeQuartic191889.AllSmall.conicRange2033 (by omega) h33041 mod sq allowed size
  by_cases h33553 : b<33553
  · exact PrimeQuartic191889.AllSmall.conicRange2065 (by omega) h33553 mod sq allowed size
  by_cases h34065 : b<34065
  · exact PrimeQuartic191889.AllSmall.conicRange2097 (by omega) h34065 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange2129 (by omega) hi mod sq allowed size
end PowerfulEuclid
