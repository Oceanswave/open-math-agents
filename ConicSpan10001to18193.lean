import LowSquareBand625x32
import LowSquareBand657x32
import LowSquareBand689x32
import LowSquareBand721x32
import LowSquareBand753x32
import LowSquareBand785x32
import LowSquareBand817x32
import LowSquareBand849x32
import LowSquareBand881x32
import ConicBand913x32
import ConicBand945x32
import ConicBand977x32
import ConicBand1009x32
import ConicBand1041x32
import ConicBand1073x32
import ConicBand1105x32
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan10001to18193 {b:ℕ} (lo:10001≤b) (hi:b<18193) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h10513 : b<10513
  · exact Cube.Primitive.Masks.lowRange625 (by omega) h10513 mod sq allowed size
  by_cases h11025 : b<11025
  · exact Cube.Primitive.Masks.lowRange657 (by omega) h11025 mod sq allowed size
  by_cases h11537 : b<11537
  · exact Cube.Primitive.Masks.lowRange689 (by omega) h11537 mod sq allowed size
  by_cases h12049 : b<12049
  · exact Cube.Primitive.Masks.lowRange721 (by omega) h12049 mod sq allowed size
  by_cases h12561 : b<12561
  · exact Cube.Primitive.Masks.lowRange753 (by omega) h12561 mod sq allowed size
  by_cases h13073 : b<13073
  · exact Cube.Primitive.Masks.lowRange785 (by omega) h13073 mod sq allowed size
  by_cases h13585 : b<13585
  · exact Cube.Primitive.Masks.lowRange817 (by omega) h13585 mod sq allowed size
  by_cases h14097 : b<14097
  · exact Cube.Primitive.Masks.lowRange849 (by omega) h14097 mod sq allowed size
  by_cases h14609 : b<14609
  · exact Cube.Primitive.Masks.lowRange881 (by omega) h14609 mod sq allowed size
  by_cases h15121 : b<15121
  · exact PrimeQuartic191889.AllSmall.conicRange913 (by omega) h15121 mod sq allowed size
  by_cases h15633 : b<15633
  · exact PrimeQuartic191889.AllSmall.conicRange945 (by omega) h15633 mod sq allowed size
  by_cases h16145 : b<16145
  · exact PrimeQuartic191889.AllSmall.conicRange977 (by omega) h16145 mod sq allowed size
  by_cases h16657 : b<16657
  · exact PrimeQuartic191889.AllSmall.conicRange1009 (by omega) h16657 mod sq allowed size
  by_cases h17169 : b<17169
  · exact PrimeQuartic191889.AllSmall.conicRange1041 (by omega) h17169 mod sq allowed size
  by_cases h17681 : b<17681
  · exact PrimeQuartic191889.AllSmall.conicRange1073 (by omega) h17681 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange1105 (by omega) hi mod sq allowed size
end PowerfulEuclid
