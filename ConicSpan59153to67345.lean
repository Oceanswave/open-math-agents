import ConicBand3697x32
import ConicBand3729x32
import ConicBand3761x32
import ConicBand3793x32
import ConicBand3825x32
import ConicBand3857x32
import ConicBand3889x32
import ConicBand3921x32
import ConicBand3953x32
import ConicBand3985x32
import ConicBand4017x32
import ConicBand4049x32
import ConicBand4081x32
import ConicBand4113x32
import ConicBand4145x32
import ConicBand4177x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan59153to67345 {b:ℕ} (lo:59153≤b) (hi:b<67345) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h59665 : b<59665
  · exact PrimeQuartic191889.AllSmall.conicRange3697 (by omega) h59665 mod sq allowed size
  by_cases h60177 : b<60177
  · exact PrimeQuartic191889.AllSmall.conicRange3729 (by omega) h60177 mod sq allowed size
  by_cases h60689 : b<60689
  · exact PrimeQuartic191889.AllSmall.conicRange3761 (by omega) h60689 mod sq allowed size
  by_cases h61201 : b<61201
  · exact PrimeQuartic191889.AllSmall.conicRange3793 (by omega) h61201 mod sq allowed size
  by_cases h61713 : b<61713
  · exact PrimeQuartic191889.AllSmall.conicRange3825 (by omega) h61713 mod sq allowed size
  by_cases h62225 : b<62225
  · exact PrimeQuartic191889.AllSmall.conicRange3857 (by omega) h62225 mod sq allowed size
  by_cases h62737 : b<62737
  · exact PrimeQuartic191889.AllSmall.conicRange3889 (by omega) h62737 mod sq allowed size
  by_cases h63249 : b<63249
  · exact PrimeQuartic191889.AllSmall.conicRange3921 (by omega) h63249 mod sq allowed size
  by_cases h63761 : b<63761
  · exact PrimeQuartic191889.AllSmall.conicRange3953 (by omega) h63761 mod sq allowed size
  by_cases h64273 : b<64273
  · exact PrimeQuartic191889.AllSmall.conicRange3985 (by omega) h64273 mod sq allowed size
  by_cases h64785 : b<64785
  · exact PrimeQuartic191889.AllSmall.conicRange4017 (by omega) h64785 mod sq allowed size
  by_cases h65297 : b<65297
  · exact PrimeQuartic191889.AllSmall.conicRange4049 (by omega) h65297 mod sq allowed size
  by_cases h65809 : b<65809
  · exact PrimeQuartic191889.AllSmall.conicRange4081 (by omega) h65809 mod sq allowed size
  by_cases h66321 : b<66321
  · exact PrimeQuartic191889.AllSmall.conicRange4113 (by omega) h66321 mod sq allowed size
  by_cases h66833 : b<66833
  · exact PrimeQuartic191889.AllSmall.conicRange4145 (by omega) h66833 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange4177 (by omega) hi mod sq allowed size
end PowerfulEuclid
