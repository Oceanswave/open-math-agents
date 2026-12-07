import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨233,1620736⟩ 781 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x233x781 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 233<q) (mod : (233*q)%16=1) (lo : 6249≤q) (hi : q<6529) : SquareGoal (233*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<781+35
  omega
end PowerfulEuclid.Cube.Primitive
