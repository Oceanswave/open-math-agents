import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [2601240738, 3, 6062373478, 7, 3, 14878787002]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨89,270241⟩ 339 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x89x339w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 2713≤q) (hi : q<2761) : SquareGoal (89*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<339+6
  omega
end PowerfulEuclid.Cube.Primitive
