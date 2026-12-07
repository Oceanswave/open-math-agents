import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 47, 3, 7, 1255650641972, 3, 219163120046, 29, 3, 11, 5, 3, 1093094234637, 352894428880, 3, 5, 499013768684, 3, 227405204205, 31, 3, 926536823020, 13, 3, 7, 5, 3, 17, 107, 3, 5, 7, 3, 918063739943, 368482759998, 3, 29, 41, 3, 83, 5, 3, 11, 23, 3, 5, 358940254076, 3, 13, 489062762132, 3, 1114175825845, 7, 3, 151825673815, 5, 3, 1079092688386, 521600992714, 3, 5, 13, 3, 37, 11, 3, 7, 19, 3, 1071421273227, 5, 3, 975446411812, 7, 3, 5, 1625103649779, 3, 17, 71, 3, 31, 109, 3, 949662489917, 5, 3, 7, 79, 3, 5, 549996061324, 3, 264664779867, 7, 3, 67, 11, 3, 61, 5, 3, 320114731029, 539569394459, 3, 5, 1378948122284, 3, 7, 1696470584683, 3, 63466825984, 17, 3, 53, 5, 3, 1498983566266, 43, 3, 5, 89]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 1403 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x1403 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 11225≤q) (hi : q<12201) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1403+122
  omega
end PowerfulEuclid.Cube.Primitive
