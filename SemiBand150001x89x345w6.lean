import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [11, 3, 4479009191, 5, 3, 6457882539]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨89,270241⟩ 345 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x89x345w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 89<q) (mod : (89*q)%16=1) (lo : 2761≤q) (hi : q<2809) : SquareGoal (89*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<345+6
  omega
end PowerfulEuclid.Cube.Primitive
