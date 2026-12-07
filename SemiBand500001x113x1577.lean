import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [11, 5, 3, 880119325281, 7, 3, 5, 19, 3, 534987495106, 97918111024, 3, 1615045601713, 1671525178584, 3, 47, 5, 3, 7, 113, 3, 5, 11, 3, 1561590672238, 7, 3, 41, 1546094237298, 3, 13, 5, 3, 11, 934413555595, 3, 5, 37, 3, 7, 17, 3, 5899650414, 13, 3, 19, 5, 3, 2119780604356, 1439760735490, 3, 5, 54975038256, 3, 479995981017, 11, 3, 17, 103, 3, 7, 5, 3, 1185003181165, 19, 3, 5, 7, 3, 13, 1792979750853, 3, 79, 43, 3, 533114012074, 5, 3, 1170745844066, 65031686062, 3, 5, 13, 3, 97, 534681438876, 3, 22521031096, 7, 3, 94249316266, 5, 3, 31, 29, 3, 5, 59, 3, 11, 2412344842178, 3, 7, 1278177281203, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨113,823562⟩ 1577 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x113x1577 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 113<q) (mod : (113*q)%16=1) (lo : 12617≤q) (hi : q<13457) : SquareGoal (113*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<1577+105
  omega
end PowerfulEuclid.Cube.Primitive
