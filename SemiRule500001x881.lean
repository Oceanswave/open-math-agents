import SemiBand500001x881x111
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x881 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 881<q) (mod : (881*q)%16=1) (lo : 500001≤881*q) (hi : 881*q<1520417) : SquareGoal (881*q) := by
  exact semi500001x881x111 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
