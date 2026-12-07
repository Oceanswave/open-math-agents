import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [7, 3, 1502178651, 13, 3, 1962672283, 11, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨113,823562⟩ 174 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x113x174w8 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 1393≤q) (hi : q<1457) : SquareGoal (113*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<174+8
  omega
end PowerfulEuclid.Cube.Primitive
