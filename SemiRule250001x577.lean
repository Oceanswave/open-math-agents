import SemiBand250001x577x73
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x577 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 577<q) (mod : (577*q)%16=1) (lo : 250001≤577*q) (hi : 577*q<500001) : SquareGoal (577*q) := by
  exact semi250001x577x73 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
