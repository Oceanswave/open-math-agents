import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [13, 3, 11, 23, 3, 37, 19269607270, 3, 7, 5, 3, 67, 14799657493, 3, 5, 7, 3, 71, 41, 3, 43, 133149093971, 3, 73698999393, 5, 3, 13, 156502627750, 3, 5, 29, 3, 17, 114121051886, 3, 11, 7, 3, 53, 5, 3, 55494248720, 37, 3, 5, 19, 3, 149741292136, 21919236902, 3, 7, 102399918292, 3, 102935648951, 5, 3, 31, 7, 3, 5, 144726164019, 3, 47, 43, 3, 13, 17, 3, 11, 5, 3, 7, 23, 3, 5, 77408552469, 3, 100989150325, 7, 3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨73,91625⟩ 684 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x73x684 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 5473≤q) (hi : q<6497) : SquareGoal (73*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<684+128
  omega
end PowerfulEuclid.Cube.Primitive
