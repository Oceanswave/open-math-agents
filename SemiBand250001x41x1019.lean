import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [31, 14023875170, 3, 13, 5, 3, 59, 406067943118, 3, 5, 367621979731, 3, 73, 23, 3, 137189146163, 7, 3, 176204347054, 5, 3, 53, 486896762465, 3, 5, 135100486274, 3, 78336708875, 575236057718, 3, 7, 31, 3, 19, 5, 3, 23, 7, 3, 5, 37, 3, 13, 29, 3, 74231384828, 153448186703, 3, 406030294290, 5, 3, 7, 11, 3, 5, 13, 3, 119281096065, 7, 3, 89, 445736270252, 3, 11, 5, 3, 319272663296, 587592967356, 3, 5, 564628563794, 3, 7, 662045392546, 3, 358122803520, 530944312943, 3, 67, 5, 3, 13, 23, 3, 5, 11, 3, 212527755724, 17, 3, 19, 83, 3, 7, 5, 3, 11, 295626989542, 3, 5, 7, 3, 156012329433, 47, 3, 17, 239964808408, 3, 71, 5, 3, 575752701908, 611585009646, 3, 5, 43, 3, 61, 11, 3, 13, 7, 3, 608392444991, 5, 3, 702329370939, 53]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 1019 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x1019 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 8153≤q) (hi : q<9177) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1019+128
  omega
end PowerfulEuclid.Cube.Primitive
