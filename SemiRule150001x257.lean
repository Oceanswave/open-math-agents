import SemiBand150001x257x73
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x257 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 150001≤257*q) (hi : 257*q<250001) : SquareGoal (257*q) := by
  exact semi150001x257x73 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
