import SemiBand250001x337x93
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x337 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 337<q) (mod : (337*q)%16=1) (lo : 250001≤337*q) (hi : 337*q<500001) : SquareGoal (337*q) := by
  exact semi250001x337x93 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
