import SemiBand500001x601x104
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x601 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 601<q) (mod : (601*q)%16=1) (lo : 500001≤601*q) (hi : 601*q<1520417) : SquareGoal (601*q) := by
  exact semi500001x601x104 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
