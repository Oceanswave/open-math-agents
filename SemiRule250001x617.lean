import SemiBand250001x617x78
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x617 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 617<q) (mod : (617*q)%16=1) (lo : 250001≤617*q) (hi : 617*q<500001) : SquareGoal (617*q) := by
  exact semi250001x617x78 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
