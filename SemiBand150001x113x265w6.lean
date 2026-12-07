import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 8775063953, 5948775183, 3, 6059999827, 381074727]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨113,823562⟩ 265 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x113x265w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 2121≤q) (hi : q<2169) : SquareGoal (113*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<265+6
  omega
end PowerfulEuclid.Cube.Primitive
