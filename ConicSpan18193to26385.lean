import ConicBand1137x32
import ConicBand1169x32
import ConicBand1201x32
import ConicBand1233x32
import ConicBand1265x32
import ConicBand1297x32
import ConicBand1329x32
import ConicBand1361x32
import ConicBand1393x32
import ConicBand1425x32
import ConicBand1457x32
import ConicBand1489x32
import ConicBand1521x32
import ConicBand1553x32
import ConicBand1585x32
import ConicBand1617x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan18193to26385 {b:ℕ} (lo:18193≤b) (hi:b<26385) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h18705 : b<18705
  · exact PrimeQuartic191889.AllSmall.conicRange1137 (by omega) h18705 mod sq allowed size
  by_cases h19217 : b<19217
  · exact PrimeQuartic191889.AllSmall.conicRange1169 (by omega) h19217 mod sq allowed size
  by_cases h19729 : b<19729
  · exact PrimeQuartic191889.AllSmall.conicRange1201 (by omega) h19729 mod sq allowed size
  by_cases h20241 : b<20241
  · exact PrimeQuartic191889.AllSmall.conicRange1233 (by omega) h20241 mod sq allowed size
  by_cases h20753 : b<20753
  · exact PrimeQuartic191889.AllSmall.conicRange1265 (by omega) h20753 mod sq allowed size
  by_cases h21265 : b<21265
  · exact PrimeQuartic191889.AllSmall.conicRange1297 (by omega) h21265 mod sq allowed size
  by_cases h21777 : b<21777
  · exact PrimeQuartic191889.AllSmall.conicRange1329 (by omega) h21777 mod sq allowed size
  by_cases h22289 : b<22289
  · exact PrimeQuartic191889.AllSmall.conicRange1361 (by omega) h22289 mod sq allowed size
  by_cases h22801 : b<22801
  · exact PrimeQuartic191889.AllSmall.conicRange1393 (by omega) h22801 mod sq allowed size
  by_cases h23313 : b<23313
  · exact PrimeQuartic191889.AllSmall.conicRange1425 (by omega) h23313 mod sq allowed size
  by_cases h23825 : b<23825
  · exact PrimeQuartic191889.AllSmall.conicRange1457 (by omega) h23825 mod sq allowed size
  by_cases h24337 : b<24337
  · exact PrimeQuartic191889.AllSmall.conicRange1489 (by omega) h24337 mod sq allowed size
  by_cases h24849 : b<24849
  · exact PrimeQuartic191889.AllSmall.conicRange1521 (by omega) h24849 mod sq allowed size
  by_cases h25361 : b<25361
  · exact PrimeQuartic191889.AllSmall.conicRange1553 (by omega) h25361 mod sq allowed size
  by_cases h25873 : b<25873
  · exact PrimeQuartic191889.AllSmall.conicRange1585 (by omega) h25873 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange1617 (by omega) hi mod sq allowed size
end PowerfulEuclid
