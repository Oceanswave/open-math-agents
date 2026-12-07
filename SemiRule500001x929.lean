import SemiBand500001x929x117
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x929 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 929<q) (mod : (929*q)%16=1) (lo : 500001≤929*q) (hi : 929*q<1520417) : SquareGoal (929*q) := by
  exact semi500001x929x117 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
