import SemiBand250001x409x77
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x409 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 409<q) (mod : (409*q)%16=1) (lo : 250001≤409*q) (hi : 409*q<500001) : SquareGoal (409*q) := by
  exact semi250001x409x77 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
