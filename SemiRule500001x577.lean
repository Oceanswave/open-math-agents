import SemiBand500001x577x109
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule500001x577 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 577<q) (mod : (577*q)%16=1) (lo : 500001≤577*q) (hi : 577*q<1520417) : SquareGoal (577*q) := by
  exact semi500001x577x109 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
