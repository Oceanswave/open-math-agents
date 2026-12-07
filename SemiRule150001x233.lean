import SemiBand150001x233x81
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x233 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 150001≤233*q) (hi : 233*q<250001) : SquareGoal (233*q) := by
  exact semi150001x233x81 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
