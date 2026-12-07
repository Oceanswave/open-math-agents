import SemiBand500001x1153x145
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x1153 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1153<q) (mod : (1153*q)%16=1) (lo : 500001≤1153*q) (hi : 1153*q<1520417) : SquareGoal (1153*q) := by
  exact semi500001x1153x145 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
