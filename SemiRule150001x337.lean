import SemiBand150001x337x56
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule150001x337 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 150001≤337*q) (hi : 337*q<250001) : SquareGoal (337*q) := by
  exact semi150001x337x56 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
