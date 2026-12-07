import SemiBand150001x241x78w13
import SemiBand150001x241x91w13
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
theorem semi150001x241x78w26 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 241<q) (mod : (241*q)%16=1) (lo : 625≤q) (hi : q<833) : SquareGoal (241*q) := by
  by_cases h : q<729
  · exact semi150001x241x78w13 qp qm lt mod lo h
  · exact semi150001x241x91w13 qp qm lt mod (by omega) hi
end PowerfulEuclid.Cube.Primitive
