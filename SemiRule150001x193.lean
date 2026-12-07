import SemiBand150001x193x98
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x193 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 150001≤193*q) (hi : 193*q<250001) : SquareGoal (193*q) := by
  exact semi150001x193x98 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
