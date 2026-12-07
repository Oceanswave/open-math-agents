import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [13, 5, 3, 11, 934413555595, 3, 5, 37]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 1607 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x17x1607w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 12857≤q) (hi : q<12921) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1607+8
  omega
end PowerfulEuclid.Cube.Primitive
