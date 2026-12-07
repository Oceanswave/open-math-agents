import ConicBand8305x32
import ConicBand8337x32
import ConicBand8369x32
import ConicBand8401x32
import ConicBand8433x32
import ConicBand8465x32
import ConicBand8497x32
import ConicBand8529x32
import ConicBand8561x32
import ConicBand8593x32
import ConicBand8625x32
import ConicBand8657x32
import ConicBand8689x32
import ConicBand8721x32
import ConicBand8753x32
import ConicBand8785x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan132881to141073 {b:ℕ} (lo:132881≤b) (hi:b<141073) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h133393 : b<133393
  · exact PrimeQuartic191889.AllSmall.conicRange8305 (by omega) h133393 mod sq allowed size
  by_cases h133905 : b<133905
  · exact PrimeQuartic191889.AllSmall.conicRange8337 (by omega) h133905 mod sq allowed size
  by_cases h134417 : b<134417
  · exact PrimeQuartic191889.AllSmall.conicRange8369 (by omega) h134417 mod sq allowed size
  by_cases h134929 : b<134929
  · exact PrimeQuartic191889.AllSmall.conicRange8401 (by omega) h134929 mod sq allowed size
  by_cases h135441 : b<135441
  · exact PrimeQuartic191889.AllSmall.conicRange8433 (by omega) h135441 mod sq allowed size
  by_cases h135953 : b<135953
  · exact PrimeQuartic191889.AllSmall.conicRange8465 (by omega) h135953 mod sq allowed size
  by_cases h136465 : b<136465
  · exact PrimeQuartic191889.AllSmall.conicRange8497 (by omega) h136465 mod sq allowed size
  by_cases h136977 : b<136977
  · exact PrimeQuartic191889.AllSmall.conicRange8529 (by omega) h136977 mod sq allowed size
  by_cases h137489 : b<137489
  · exact PrimeQuartic191889.AllSmall.conicRange8561 (by omega) h137489 mod sq allowed size
  by_cases h138001 : b<138001
  · exact PrimeQuartic191889.AllSmall.conicRange8593 (by omega) h138001 mod sq allowed size
  by_cases h138513 : b<138513
  · exact PrimeQuartic191889.AllSmall.conicRange8625 (by omega) h138513 mod sq allowed size
  by_cases h139025 : b<139025
  · exact PrimeQuartic191889.AllSmall.conicRange8657 (by omega) h139025 mod sq allowed size
  by_cases h139537 : b<139537
  · exact PrimeQuartic191889.AllSmall.conicRange8689 (by omega) h139537 mod sq allowed size
  by_cases h140049 : b<140049
  · exact PrimeQuartic191889.AllSmall.conicRange8721 (by omega) h140049 mod sq allowed size
  by_cases h140561 : b<140561
  · exact PrimeQuartic191889.AllSmall.conicRange8753 (by omega) h140561 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange8785 (by omega) hi mod sq allowed size
end PowerfulEuclid
