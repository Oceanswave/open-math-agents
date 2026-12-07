import SemiBand500001x769x97
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x769 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 769<q) (mod : (769*q)%16=1) (lo : 500001≤769*q) (hi : 769*q<1520417) : SquareGoal (769*q) := by
  exact semi500001x769x97 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
