import ConicBand8817x32
import ConicBand8849x32
import ConicBand8881x32
import ConicBand8913x32
import ConicBand8945x32
import ConicBand8977x32
import ConicBand9009x32
import ConicBand9041x32
import ConicBand9073x32
import ConicBand9105x32
import ConicBand9137x32
import ConicBand9169x32
import ConicBand9201x32
import ConicBand9233x32
import ConicBand9265x32
import ConicBand9297x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan141073to149265 {b:ℕ} (lo:141073≤b) (hi:b<149265) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h141585 : b<141585
  · exact PrimeQuartic191889.AllSmall.conicRange8817 (by omega) h141585 mod sq allowed size
  by_cases h142097 : b<142097
  · exact PrimeQuartic191889.AllSmall.conicRange8849 (by omega) h142097 mod sq allowed size
  by_cases h142609 : b<142609
  · exact PrimeQuartic191889.AllSmall.conicRange8881 (by omega) h142609 mod sq allowed size
  by_cases h143121 : b<143121
  · exact PrimeQuartic191889.AllSmall.conicRange8913 (by omega) h143121 mod sq allowed size
  by_cases h143633 : b<143633
  · exact PrimeQuartic191889.AllSmall.conicRange8945 (by omega) h143633 mod sq allowed size
  by_cases h144145 : b<144145
  · exact PrimeQuartic191889.AllSmall.conicRange8977 (by omega) h144145 mod sq allowed size
  by_cases h144657 : b<144657
  · exact PrimeQuartic191889.AllSmall.conicRange9009 (by omega) h144657 mod sq allowed size
  by_cases h145169 : b<145169
  · exact PrimeQuartic191889.AllSmall.conicRange9041 (by omega) h145169 mod sq allowed size
  by_cases h145681 : b<145681
  · exact PrimeQuartic191889.AllSmall.conicRange9073 (by omega) h145681 mod sq allowed size
  by_cases h146193 : b<146193
  · exact PrimeQuartic191889.AllSmall.conicRange9105 (by omega) h146193 mod sq allowed size
  by_cases h146705 : b<146705
  · exact PrimeQuartic191889.AllSmall.conicRange9137 (by omega) h146705 mod sq allowed size
  by_cases h147217 : b<147217
  · exact PrimeQuartic191889.AllSmall.conicRange9169 (by omega) h147217 mod sq allowed size
  by_cases h147729 : b<147729
  · exact PrimeQuartic191889.AllSmall.conicRange9201 (by omega) h147729 mod sq allowed size
  by_cases h148241 : b<148241
  · exact PrimeQuartic191889.AllSmall.conicRange9233 (by omega) h148241 mod sq allowed size
  by_cases h148753 : b<148753
  · exact PrimeQuartic191889.AllSmall.conicRange9265 (by omega) h148753 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange9297 (by omega) hi mod sq allowed size
end PowerfulEuclid
