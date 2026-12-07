import SemiBand250001x521x66
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x521 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 521<q) (mod : (521*q)%16=1) (lo : 250001≤521*q) (hi : 521*q<500001) : SquareGoal (521*q) := by
  exact semi250001x521x66 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
