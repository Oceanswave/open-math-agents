import SemiBand500001x593x106
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x593 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 593<q) (mod : (593*q)%16=1) (lo : 500001≤593*q) (hi : 593*q<1520417) : SquareGoal (593*q) := by
  exact semi500001x593x106 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
