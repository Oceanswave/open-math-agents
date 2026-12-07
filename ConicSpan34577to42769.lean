import ConicBand2161x32
import ConicBand2193x32
import ConicBand2225x32
import ConicBand2257x32
import ConicBand2289x32
import ConicBand2321x32
import ConicBand2353x32
import ConicBand2385x32
import ConicBand2417x32
import ConicBand2449x32
import ConicBand2481x32
import ConicBand2513x32
import ConicBand2545x32
import ConicBand2577x32
import ConicBand2609x32
import ConicBand2641x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan34577to42769 {b:ℕ} (lo:34577≤b) (hi:b<42769) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h35089 : b<35089
  · exact PrimeQuartic191889.AllSmall.conicRange2161 (by omega) h35089 mod sq allowed size
  by_cases h35601 : b<35601
  · exact PrimeQuartic191889.AllSmall.conicRange2193 (by omega) h35601 mod sq allowed size
  by_cases h36113 : b<36113
  · exact PrimeQuartic191889.AllSmall.conicRange2225 (by omega) h36113 mod sq allowed size
  by_cases h36625 : b<36625
  · exact PrimeQuartic191889.AllSmall.conicRange2257 (by omega) h36625 mod sq allowed size
  by_cases h37137 : b<37137
  · exact PrimeQuartic191889.AllSmall.conicRange2289 (by omega) h37137 mod sq allowed size
  by_cases h37649 : b<37649
  · exact PrimeQuartic191889.AllSmall.conicRange2321 (by omega) h37649 mod sq allowed size
  by_cases h38161 : b<38161
  · exact PrimeQuartic191889.AllSmall.conicRange2353 (by omega) h38161 mod sq allowed size
  by_cases h38673 : b<38673
  · exact PrimeQuartic191889.AllSmall.conicRange2385 (by omega) h38673 mod sq allowed size
  by_cases h39185 : b<39185
  · exact PrimeQuartic191889.AllSmall.conicRange2417 (by omega) h39185 mod sq allowed size
  by_cases h39697 : b<39697
  · exact PrimeQuartic191889.AllSmall.conicRange2449 (by omega) h39697 mod sq allowed size
  by_cases h40209 : b<40209
  · exact PrimeQuartic191889.AllSmall.conicRange2481 (by omega) h40209 mod sq allowed size
  by_cases h40721 : b<40721
  · exact PrimeQuartic191889.AllSmall.conicRange2513 (by omega) h40721 mod sq allowed size
  by_cases h41233 : b<41233
  · exact PrimeQuartic191889.AllSmall.conicRange2545 (by omega) h41233 mod sq allowed size
  by_cases h41745 : b<41745
  · exact PrimeQuartic191889.AllSmall.conicRange2577 (by omega) h41745 mod sq allowed size
  by_cases h42257 : b<42257
  · exact PrimeQuartic191889.AllSmall.conicRange2609 (by omega) h42257 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange2641 (by omega) hi mod sq allowed size
end PowerfulEuclid
