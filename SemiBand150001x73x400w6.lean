import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 8955122065, 11698901012, 3, 53, 7]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨73,91625⟩ 400 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x73x400w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3201≤q) (hi : q<3249) : SquareGoal (73*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<400+6
  omega
end PowerfulEuclid.Cube.Primitive
