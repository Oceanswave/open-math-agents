import ConicBand7793x32
import ConicBand7825x32
import ConicBand7857x32
import ConicBand7889x32
import ConicBand7921x32
import ConicBand7953x32
import ConicBand7985x32
import ConicBand8017x32
import ConicBand8049x32
import ConicBand8081x32
import ConicBand8113x32
import ConicBand8145x32
import ConicBand8177x32
import ConicBand8209x32
import ConicBand8241x32
import ConicBand8273x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan124689to132881 {b:ℕ} (lo:124689≤b) (hi:b<132881) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h125201 : b<125201
  · exact PrimeQuartic191889.AllSmall.conicRange7793 (by omega) h125201 mod sq allowed size
  by_cases h125713 : b<125713
  · exact PrimeQuartic191889.AllSmall.conicRange7825 (by omega) h125713 mod sq allowed size
  by_cases h126225 : b<126225
  · exact PrimeQuartic191889.AllSmall.conicRange7857 (by omega) h126225 mod sq allowed size
  by_cases h126737 : b<126737
  · exact PrimeQuartic191889.AllSmall.conicRange7889 (by omega) h126737 mod sq allowed size
  by_cases h127249 : b<127249
  · exact PrimeQuartic191889.AllSmall.conicRange7921 (by omega) h127249 mod sq allowed size
  by_cases h127761 : b<127761
  · exact PrimeQuartic191889.AllSmall.conicRange7953 (by omega) h127761 mod sq allowed size
  by_cases h128273 : b<128273
  · exact PrimeQuartic191889.AllSmall.conicRange7985 (by omega) h128273 mod sq allowed size
  by_cases h128785 : b<128785
  · exact PrimeQuartic191889.AllSmall.conicRange8017 (by omega) h128785 mod sq allowed size
  by_cases h129297 : b<129297
  · exact PrimeQuartic191889.AllSmall.conicRange8049 (by omega) h129297 mod sq allowed size
  by_cases h129809 : b<129809
  · exact PrimeQuartic191889.AllSmall.conicRange8081 (by omega) h129809 mod sq allowed size
  by_cases h130321 : b<130321
  · exact PrimeQuartic191889.AllSmall.conicRange8113 (by omega) h130321 mod sq allowed size
  by_cases h130833 : b<130833
  · exact PrimeQuartic191889.AllSmall.conicRange8145 (by omega) h130833 mod sq allowed size
  by_cases h131345 : b<131345
  · exact PrimeQuartic191889.AllSmall.conicRange8177 (by omega) h131345 mod sq allowed size
  by_cases h131857 : b<131857
  · exact PrimeQuartic191889.AllSmall.conicRange8209 (by omega) h131857 mod sq allowed size
  by_cases h132369 : b<132369
  · exact PrimeQuartic191889.AllSmall.conicRange8241 (by omega) h132369 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange8273 (by omega) hi mod sq allowed size
end PowerfulEuclid
