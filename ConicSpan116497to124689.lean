import ConicBand7281x32
import ConicBand7313x32
import ConicBand7345x32
import ConicBand7377x32
import ConicBand7409x32
import ConicBand7441x32
import ConicBand7473x32
import ConicBand7505x32
import ConicBand7537x32
import ConicBand7569x32
import ConicBand7601x32
import ConicBand7633x32
import ConicBand7665x32
import ConicBand7697x32
import ConicBand7729x32
import ConicBand7761x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan116497to124689 {b:ℕ} (lo:116497≤b) (hi:b<124689) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h117009 : b<117009
  · exact PrimeQuartic191889.AllSmall.conicRange7281 (by omega) h117009 mod sq allowed size
  by_cases h117521 : b<117521
  · exact PrimeQuartic191889.AllSmall.conicRange7313 (by omega) h117521 mod sq allowed size
  by_cases h118033 : b<118033
  · exact PrimeQuartic191889.AllSmall.conicRange7345 (by omega) h118033 mod sq allowed size
  by_cases h118545 : b<118545
  · exact PrimeQuartic191889.AllSmall.conicRange7377 (by omega) h118545 mod sq allowed size
  by_cases h119057 : b<119057
  · exact PrimeQuartic191889.AllSmall.conicRange7409 (by omega) h119057 mod sq allowed size
  by_cases h119569 : b<119569
  · exact PrimeQuartic191889.AllSmall.conicRange7441 (by omega) h119569 mod sq allowed size
  by_cases h120081 : b<120081
  · exact PrimeQuartic191889.AllSmall.conicRange7473 (by omega) h120081 mod sq allowed size
  by_cases h120593 : b<120593
  · exact PrimeQuartic191889.AllSmall.conicRange7505 (by omega) h120593 mod sq allowed size
  by_cases h121105 : b<121105
  · exact PrimeQuartic191889.AllSmall.conicRange7537 (by omega) h121105 mod sq allowed size
  by_cases h121617 : b<121617
  · exact PrimeQuartic191889.AllSmall.conicRange7569 (by omega) h121617 mod sq allowed size
  by_cases h122129 : b<122129
  · exact PrimeQuartic191889.AllSmall.conicRange7601 (by omega) h122129 mod sq allowed size
  by_cases h122641 : b<122641
  · exact PrimeQuartic191889.AllSmall.conicRange7633 (by omega) h122641 mod sq allowed size
  by_cases h123153 : b<123153
  · exact PrimeQuartic191889.AllSmall.conicRange7665 (by omega) h123153 mod sq allowed size
  by_cases h123665 : b<123665
  · exact PrimeQuartic191889.AllSmall.conicRange7697 (by omega) h123665 mod sq allowed size
  by_cases h124177 : b<124177
  · exact PrimeQuartic191889.AllSmall.conicRange7729 (by omega) h124177 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange7761 (by omega) hi mod sq allowed size
end PowerfulEuclid
