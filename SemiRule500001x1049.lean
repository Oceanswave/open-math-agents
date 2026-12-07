import SemiBand500001x1049x132
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x1049 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1049<q) (mod : (1049*q)%16=1) (lo : 500001≤1049*q) (hi : 1049*q<1520417) : SquareGoal (1049*q) := by
  exact semi500001x1049x132 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
