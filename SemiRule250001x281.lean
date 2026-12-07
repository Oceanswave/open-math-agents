import SemiBand250001x281x112
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
set_option maxHeartbeats 4000000 in
theorem semiRule250001x281 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 250001≤281*q) (hi : 281*q<500001) : SquareGoal (281*q) := by
  exact semi250001x281x112 qp qm lt mod (by clear mod;omega) (by clear mod;omega)
end PowerfulEuclid.Cube.Primitive
