import SemiBand150001x433x55
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x433 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 433<q) (mod : (433*q)%16=1) (lo : 150001≤433*q) (hi : 433*q<250001) : SquareGoal (433*q) := by
  exact semi150001x433x55 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
