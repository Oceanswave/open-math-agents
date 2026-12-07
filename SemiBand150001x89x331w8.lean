import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 13441307987, 5, 3, 7, 5111284121, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨89,270241⟩ 331 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x89x331w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 2649≤q) (hi : q<2713) : SquareGoal (89*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<331+8
  omega
end PowerfulEuclid.Cube.Primitive
