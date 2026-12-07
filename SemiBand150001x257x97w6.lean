import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 13, 3, 208395403, 19]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨257,2786458⟩ 97 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi150001x257x97w6 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 257<q) (mod : (257*q)%16=1) (lo : 777≤q) (hi : q<825) : SquareGoal (257*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<97+6
  omega
end PowerfulEuclid.Cube.Primitive
