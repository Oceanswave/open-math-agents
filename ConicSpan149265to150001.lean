import ConicBand9329x32
import ConicBand9361x14
namespace PowerfulEuclid
open Cube.Primitive
theorem conicSpan149265to150001 {b:ℕ} (lo:149265≤b) (hi:b<150001) (mod:b%16=1) (sq:Squarefree b) (allowed:∀ p∈b.primeFactors,p%8=1) (size:b.primeFactors.card≤2) : SquareGoal b := by
  by_cases h149777 : b<149777
  · exact PrimeQuartic191889.AllSmall.conicRange9329 (by omega) h149777 mod sq allowed size
  exact PrimeQuartic191889.AllSmall.conicRange9361 (by omega) hi mod sq allowed size
end PowerfulEuclid
