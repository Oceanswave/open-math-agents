import ConicBand5233x32
import ConicBand5265x32
import ConicBand5297x32
import ConicBand5329x32
import ConicBand5361x32
import ConicBand5393x32
import ConicBand5425x32
import ConicBand5457x32
import ConicBand5489x32
import ConicBand5521x32
import ConicBand5553x32
import ConicBand5585x32
import ConicBand5617x32
import ConicBand5649x32
import ConicBand5681x32
import ConicBand5713x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan83729to91921 {b:ℕ} (lo:83729≤b) (hi:b<91921) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h84241 : b<84241
  · exact PrimeQuartic191889.AllSmall.conicRange5233 (by omega) h84241 mod sq allowed size
  by_cases h84753 : b<84753
  · exact PrimeQuartic191889.AllSmall.conicRange5265 (by omega) h84753 mod sq allowed size
  by_cases h85265 : b<85265
  · exact PrimeQuartic191889.AllSmall.conicRange5297 (by omega) h85265 mod sq allowed size
  by_cases h85777 : b<85777
  · exact PrimeQuartic191889.AllSmall.conicRange5329 (by omega) h85777 mod sq allowed size
  by_cases h86289 : b<86289
  · exact PrimeQuartic191889.AllSmall.conicRange5361 (by omega) h86289 mod sq allowed size
  by_cases h86801 : b<86801
  · exact PrimeQuartic191889.AllSmall.conicRange5393 (by omega) h86801 mod sq allowed size
  by_cases h87313 : b<87313
  · exact PrimeQuartic191889.AllSmall.conicRange5425 (by omega) h87313 mod sq allowed size
  by_cases h87825 : b<87825
  · exact PrimeQuartic191889.AllSmall.conicRange5457 (by omega) h87825 mod sq allowed size
  by_cases h88337 : b<88337
  · exact PrimeQuartic191889.AllSmall.conicRange5489 (by omega) h88337 mod sq allowed size
  by_cases h88849 : b<88849
  · exact PrimeQuartic191889.AllSmall.conicRange5521 (by omega) h88849 mod sq allowed size
  by_cases h89361 : b<89361
  · exact PrimeQuartic191889.AllSmall.conicRange5553 (by omega) h89361 mod sq allowed size
  by_cases h89873 : b<89873
  · exact PrimeQuartic191889.AllSmall.conicRange5585 (by omega) h89873 mod sq allowed size
  by_cases h90385 : b<90385
  · exact PrimeQuartic191889.AllSmall.conicRange5617 (by omega) h90385 mod sq allowed size
  by_cases h90897 : b<90897
  · exact PrimeQuartic191889.AllSmall.conicRange5649 (by omega) h90897 mod sq allowed size
  by_cases h91409 : b<91409
  · exact PrimeQuartic191889.AllSmall.conicRange5681 (by omega) h91409 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange5713 (by omega) hi mod sq allowed size
end PowerfulEuclid
