import SemiBand250001x673x85
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x673 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 673<q) (mod : (673*q)%16=1) (lo : 250001≤673*q) (hi : 673*q<500001) : SquareGoal (673*q) := by
  exact semi250001x673x85 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
