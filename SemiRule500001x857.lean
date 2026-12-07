import SemiBand500001x857x108
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x857 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 857<q) (mod : (857*q)%16=1) (lo : 500001≤857*q) (hi : 857*q<1520417) : SquareGoal (857*q) := by
  exact semi500001x857x108 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
