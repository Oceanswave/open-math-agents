import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [11, 3, 5, 8560786309, 3, 1208188061]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨73,91625⟩ 411 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x73x411w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 3289≤q) (hi : q<3337) : SquareGoal (73*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<411+6
  omega
end PowerfulEuclid.Cube.Primitive
