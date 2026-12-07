import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 208395403, 19, 3, 7, 29]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨281,1340430⟩ 100 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x281x100w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 281<q) (mod : (281*q)%16=1) (lo : 801≤q) (hi : q<849) : SquareGoal (281*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<100+6
  omega
end PowerfulEuclid.Cube.Primitive
