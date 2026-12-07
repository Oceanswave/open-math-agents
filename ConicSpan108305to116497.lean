import ConicBand6769x32
import ConicBand6801x32
import ConicBand6833x32
import ConicBand6865x32
import ConicBand6897x32
import ConicBand6929x32
import ConicBand6961x32
import ConicBand6993x32
import ConicBand7025x32
import ConicBand7057x32
import ConicBand7089x32
import ConicBand7121x32
import ConicBand7153x32
import ConicBand7185x32
import ConicBand7217x32
import ConicBand7249x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan108305to116497 {b:ℕ} (lo:108305≤b) (hi:b<116497) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h108817 : b<108817
  · exact PrimeQuartic191889.AllSmall.conicRange6769 (by omega) h108817 mod sq allowed size
  by_cases h109329 : b<109329
  · exact PrimeQuartic191889.AllSmall.conicRange6801 (by omega) h109329 mod sq allowed size
  by_cases h109841 : b<109841
  · exact PrimeQuartic191889.AllSmall.conicRange6833 (by omega) h109841 mod sq allowed size
  by_cases h110353 : b<110353
  · exact PrimeQuartic191889.AllSmall.conicRange6865 (by omega) h110353 mod sq allowed size
  by_cases h110865 : b<110865
  · exact PrimeQuartic191889.AllSmall.conicRange6897 (by omega) h110865 mod sq allowed size
  by_cases h111377 : b<111377
  · exact PrimeQuartic191889.AllSmall.conicRange6929 (by omega) h111377 mod sq allowed size
  by_cases h111889 : b<111889
  · exact PrimeQuartic191889.AllSmall.conicRange6961 (by omega) h111889 mod sq allowed size
  by_cases h112401 : b<112401
  · exact PrimeQuartic191889.AllSmall.conicRange6993 (by omega) h112401 mod sq allowed size
  by_cases h112913 : b<112913
  · exact PrimeQuartic191889.AllSmall.conicRange7025 (by omega) h112913 mod sq allowed size
  by_cases h113425 : b<113425
  · exact PrimeQuartic191889.AllSmall.conicRange7057 (by omega) h113425 mod sq allowed size
  by_cases h113937 : b<113937
  · exact PrimeQuartic191889.AllSmall.conicRange7089 (by omega) h113937 mod sq allowed size
  by_cases h114449 : b<114449
  · exact PrimeQuartic191889.AllSmall.conicRange7121 (by omega) h114449 mod sq allowed size
  by_cases h114961 : b<114961
  · exact PrimeQuartic191889.AllSmall.conicRange7153 (by omega) h114961 mod sq allowed size
  by_cases h115473 : b<115473
  · exact PrimeQuartic191889.AllSmall.conicRange7185 (by omega) h115473 mod sq allowed size
  by_cases h115985 : b<115985
  · exact PrimeQuartic191889.AllSmall.conicRange7217 (by omega) h115985 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange7249 (by omega) hi mod sq allowed size
end PowerfulEuclid
