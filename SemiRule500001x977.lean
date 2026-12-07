import SemiBand500001x977x123
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x977 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 977<q) (mod : (977*q)%16=1) (lo : 500001≤977*q) (hi : 977*q<1520417) : SquareGoal (977*q) := by
  exact semi500001x977x123 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
