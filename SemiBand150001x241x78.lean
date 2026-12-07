import SemiBand150001x241x78w26
import SemiBand150001x241x104w26
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x241x78 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 625≤q) (hi : q<1041) : SquareGoal (241*q) := by
  by_cases h : q<833
  · exact semi150001x241x78w26 qp qm lt mod lo h
  · exact semi150001x241x104w26 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
