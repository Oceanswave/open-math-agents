import SemiBand150001x409x52
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x409 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 409<q) (mod : (409*q)%16=1) (lo : 150001≤409*q) (hi : 409*q<250001) : SquareGoal (409*q) := by
  exact semi150001x409x52 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
