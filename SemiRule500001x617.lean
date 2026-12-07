import SemiBand500001x617x102
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x617 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 617<q) (mod : (617*q)%16=1) (lo : 500001≤617*q) (hi : 617*q<1520417) : SquareGoal (617*q) := by
  exact semi500001x617x102 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
