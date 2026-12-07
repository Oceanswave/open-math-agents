import ConicBand4209x32
import ConicBand4241x32
import ConicBand4273x32
import ConicBand4305x32
import ConicBand4337x32
import ConicBand4369x32
import ConicBand4401x32
import ConicBand4433x32
import ConicBand4465x32
import ConicBand4497x32
import ConicBand4529x32
import ConicBand4561x32
import ConicBand4593x32
import ConicBand4625x32
import ConicBand4657x32
import ConicBand4689x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan67345to75537 {b:ℕ} (lo:67345≤b) (hi:b<75537) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h67857 : b<67857
  · exact PrimeQuartic191889.AllSmall.conicRange4209 (by omega) h67857 mod sq allowed size
  by_cases h68369 : b<68369
  · exact PrimeQuartic191889.AllSmall.conicRange4241 (by omega) h68369 mod sq allowed size
  by_cases h68881 : b<68881
  · exact PrimeQuartic191889.AllSmall.conicRange4273 (by omega) h68881 mod sq allowed size
  by_cases h69393 : b<69393
  · exact PrimeQuartic191889.AllSmall.conicRange4305 (by omega) h69393 mod sq allowed size
  by_cases h69905 : b<69905
  · exact PrimeQuartic191889.AllSmall.conicRange4337 (by omega) h69905 mod sq allowed size
  by_cases h70417 : b<70417
  · exact PrimeQuartic191889.AllSmall.conicRange4369 (by omega) h70417 mod sq allowed size
  by_cases h70929 : b<70929
  · exact PrimeQuartic191889.AllSmall.conicRange4401 (by omega) h70929 mod sq allowed size
  by_cases h71441 : b<71441
  · exact PrimeQuartic191889.AllSmall.conicRange4433 (by omega) h71441 mod sq allowed size
  by_cases h71953 : b<71953
  · exact PrimeQuartic191889.AllSmall.conicRange4465 (by omega) h71953 mod sq allowed size
  by_cases h72465 : b<72465
  · exact PrimeQuartic191889.AllSmall.conicRange4497 (by omega) h72465 mod sq allowed size
  by_cases h72977 : b<72977
  · exact PrimeQuartic191889.AllSmall.conicRange4529 (by omega) h72977 mod sq allowed size
  by_cases h73489 : b<73489
  · exact PrimeQuartic191889.AllSmall.conicRange4561 (by omega) h73489 mod sq allowed size
  by_cases h74001 : b<74001
  · exact PrimeQuartic191889.AllSmall.conicRange4593 (by omega) h74001 mod sq allowed size
  by_cases h74513 : b<74513
  · exact PrimeQuartic191889.AllSmall.conicRange4625 (by omega) h74513 mod sq allowed size
  by_cases h75025 : b<75025
  · exact PrimeQuartic191889.AllSmall.conicRange4657 (by omega) h75025 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange4689 (by omega) hi mod sq allowed size
end PowerfulEuclid
