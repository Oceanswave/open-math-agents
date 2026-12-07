import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 3, 7, 11, 3, 5, 17, 3, 13, 7, 3, 61, 2552754303451, 3, 11, 5, 3, 2539065833004, 4918449165444, 3, 5, 13, 3, 7, 1522607710864, 3, 19, 47, 3, 43, 5, 3, 2977824289059, 574394974374, 3, 5, 11, 3, 2052697178303, 4114720283929, 3, 59, 2443556801219, 3, 7, 5, 3, 11, 569250306278, 3, 5, 7, 3, 131, 5824672483802, 3, 3598989485137, 17, 3, 4555016465780, 5, 3, 101, 1435193375117, 3, 5, 2624827420074, 3, 5420842055745, 11, 3, 1120126391606, 7, 3, 17, 5, 3, 1569772625868, 41, 3, 5, 6255284024053, 3, 19, 1181141648216, 3, 7, 3290670962766, 3, 53, 5, 3, 4185101773135, 7, 3, 5, 237214639698, 3, 31, 13, 3, 3101645678112, 11, 3, 4625480984166, 5, 3, 7, 17, 3, 5, 71, 3, 11, 7, 3, 2147003136664, 97, 3, 41, 5, 3, 73, 137, 3, 5, 4571382998798, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2223 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2223 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 17785≤q) (hi : q<18809) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2223+128
  omega
end PowerfulEuclid.Cube.Primitive
