import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [561203894, 5, 3, 7, 774624188, 3, 5, 239771465]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨193,1048998⟩ 122 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x193x122w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 193<q) (mod : (193*q)%16=1) (lo : 977≤q) (hi : q<1041) : SquareGoal (193*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<122+8
  omega
end PowerfulEuclid.Cube.Primitive
