import SemiBand500001x1129x142
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x1129 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1129<q) (mod : (1129*q)%16=1) (lo : 500001≤1129*q) (hi : 1129*q<1520417) : SquareGoal (1129*q) := by
  exact semi500001x1129x142 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
