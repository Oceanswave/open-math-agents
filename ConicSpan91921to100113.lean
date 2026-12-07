import ConicBand5745x32
import ConicBand5777x32
import ConicBand5809x32
import ConicBand5841x32
import ConicBand5873x32
import ConicBand5905x32
import ConicBand5937x32
import ConicBand5969x32
import ConicBand6001x32
import ConicBand6033x32
import ConicBand6065x32
import ConicBand6097x32
import ConicBand6129x32
import ConicBand6161x32
import ConicBand6193x32
import ConicBand6225x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan91921to100113 {b:ℕ} (lo:91921≤b) (hi:b<100113) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h92433 : b<92433
  · exact PrimeQuartic191889.AllSmall.conicRange5745 (by omega) h92433 mod sq allowed size
  by_cases h92945 : b<92945
  · exact PrimeQuartic191889.AllSmall.conicRange5777 (by omega) h92945 mod sq allowed size
  by_cases h93457 : b<93457
  · exact PrimeQuartic191889.AllSmall.conicRange5809 (by omega) h93457 mod sq allowed size
  by_cases h93969 : b<93969
  · exact PrimeQuartic191889.AllSmall.conicRange5841 (by omega) h93969 mod sq allowed size
  by_cases h94481 : b<94481
  · exact PrimeQuartic191889.AllSmall.conicRange5873 (by omega) h94481 mod sq allowed size
  by_cases h94993 : b<94993
  · exact PrimeQuartic191889.AllSmall.conicRange5905 (by omega) h94993 mod sq allowed size
  by_cases h95505 : b<95505
  · exact PrimeQuartic191889.AllSmall.conicRange5937 (by omega) h95505 mod sq allowed size
  by_cases h96017 : b<96017
  · exact PrimeQuartic191889.AllSmall.conicRange5969 (by omega) h96017 mod sq allowed size
  by_cases h96529 : b<96529
  · exact PrimeQuartic191889.AllSmall.conicRange6001 (by omega) h96529 mod sq allowed size
  by_cases h97041 : b<97041
  · exact PrimeQuartic191889.AllSmall.conicRange6033 (by omega) h97041 mod sq allowed size
  by_cases h97553 : b<97553
  · exact PrimeQuartic191889.AllSmall.conicRange6065 (by omega) h97553 mod sq allowed size
  by_cases h98065 : b<98065
  · exact PrimeQuartic191889.AllSmall.conicRange6097 (by omega) h98065 mod sq allowed size
  by_cases h98577 : b<98577
  · exact PrimeQuartic191889.AllSmall.conicRange6129 (by omega) h98577 mod sq allowed size
  by_cases h99089 : b<99089
  · exact PrimeQuartic191889.AllSmall.conicRange6161 (by omega) h99089 mod sq allowed size
  by_cases h99601 : b<99601
  · exact PrimeQuartic191889.AllSmall.conicRange6193 (by omega) h99601 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange6225 (by omega) hi mod sq allowed size
end PowerfulEuclid
