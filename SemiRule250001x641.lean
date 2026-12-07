import SemiBand250001x641x81
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x641 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 641<q) (mod : (641*q)%16=1) (lo : 250001≤641*q) (hi : 641*q<500001) : SquareGoal (641*q) := by
  exact semi250001x641x81 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
