import ConicBand2673x32
import ConicBand2705x32
import ConicBand2737x32
import ConicBand2769x32
import ConicBand2801x32
import ConicBand2833x32
import ConicBand2865x32
import ConicBand2897x32
import ConicBand2929x32
import ConicBand2961x32
import ConicBand2993x32
import ConicBand3025x32
import ConicBand3057x32
import ConicBand3089x32
import ConicBand3121x32
import ConicBand3153x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan42769to50961 {b:ℕ} (lo:42769≤b) (hi:b<50961) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h43281 : b<43281
  · exact PrimeQuartic191889.AllSmall.conicRange2673 (by omega) h43281 mod sq allowed size
  by_cases h43793 : b<43793
  · exact PrimeQuartic191889.AllSmall.conicRange2705 (by omega) h43793 mod sq allowed size
  by_cases h44305 : b<44305
  · exact PrimeQuartic191889.AllSmall.conicRange2737 (by omega) h44305 mod sq allowed size
  by_cases h44817 : b<44817
  · exact PrimeQuartic191889.AllSmall.conicRange2769 (by omega) h44817 mod sq allowed size
  by_cases h45329 : b<45329
  · exact PrimeQuartic191889.AllSmall.conicRange2801 (by omega) h45329 mod sq allowed size
  by_cases h45841 : b<45841
  · exact PrimeQuartic191889.AllSmall.conicRange2833 (by omega) h45841 mod sq allowed size
  by_cases h46353 : b<46353
  · exact PrimeQuartic191889.AllSmall.conicRange2865 (by omega) h46353 mod sq allowed size
  by_cases h46865 : b<46865
  · exact PrimeQuartic191889.AllSmall.conicRange2897 (by omega) h46865 mod sq allowed size
  by_cases h47377 : b<47377
  · exact PrimeQuartic191889.AllSmall.conicRange2929 (by omega) h47377 mod sq allowed size
  by_cases h47889 : b<47889
  · exact PrimeQuartic191889.AllSmall.conicRange2961 (by omega) h47889 mod sq allowed size
  by_cases h48401 : b<48401
  · exact PrimeQuartic191889.AllSmall.conicRange2993 (by omega) h48401 mod sq allowed size
  by_cases h48913 : b<48913
  · exact PrimeQuartic191889.AllSmall.conicRange3025 (by omega) h48913 mod sq allowed size
  by_cases h49425 : b<49425
  · exact PrimeQuartic191889.AllSmall.conicRange3057 (by omega) h49425 mod sq allowed size
  by_cases h49937 : b<49937
  · exact PrimeQuartic191889.AllSmall.conicRange3089 (by omega) h49937 mod sq allowed size
  by_cases h50449 : b<50449
  · exact PrimeQuartic191889.AllSmall.conicRange3121 (by omega) h50449 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange3153 (by omega) hi mod sq allowed size
end PowerfulEuclid
