import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [13, 3, 1404513666174, 5, 3, 7, 11, 3, 5, 8365095994991, 3, 103, 7, 3, 19, 37, 3, 11, 5, 3, 157, 101, 3, 5, 71, 3, 7, 17, 3, 113, 16095515799758, 3, 97, 5, 3, 17238706850010, 29, 3, 5, 11, 3, 8865766352413, 14504673687124, 3, 17, 15214584836587, 3, 7, 5, 3, 11, 15625679656267, 3, 5, 7, 3, 16102801884675, 4993867558964, 3, 83, 17561036275544, 3, 31, 5, 3, 13, 11081454210950, 3, 5, 59, 3, 19, 11, 3, 41, 7, 3, 6859178656021, 5, 3, 131, 43, 3, 5, 12707694717446, 3, 17674876773625, 9158955395252, 3, 7, 19, 3, 13783229828429, 5, 3, 17, 7, 3, 5, 20839429944589, 3, 4328926660967, 9567511577572, 3, 13, 11, 3, 89, 5, 3, 7, 167, 3, 5, 103, 3, 11, 7, 3, 5029877837567, 15360813084736, 3, 101, 5, 3, 15380130069204, 37, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 3375 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x3375 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 27001≤q) (hi : q<28025) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<3375+128
  omega
end PowerfulEuclid.Cube.Primitive
