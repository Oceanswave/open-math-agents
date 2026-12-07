import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 336311035, 5, 3, 17, 1002032394, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨1201,1515860508⟩ 151 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi500001x1201x151 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1201<q) (mod : (1201*q)%16=1) (lo : 1209≤q) (hi : q<1273) : SquareGoal (1201*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<151+8
  omega
end PowerfulEuclid.Cube.Primitive
