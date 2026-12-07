import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 11, 5, 3, 111519358, 178618110]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨257,2786458⟩ 91 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x257x91w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 729≤q) (hi : q<777) : SquareGoal (257*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<91+6
  omega
end PowerfulEuclid.Cube.Primitive
