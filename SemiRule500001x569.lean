import SemiBand500001x569x110
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x569 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 569<q) (mod : (569*q)%16=1) (lo : 500001≤569*q) (hi : 569*q<1520417) : SquareGoal (569*q) := by
  exact semi500001x569x110 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
