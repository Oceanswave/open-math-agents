import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 11, 3, 31, 13564296623800, 3, 7, 12636959489522, 3, 71, 5, 3, 11, 7, 3, 5, 15014209315233, 3, 17, 59, 3, 874441934666, 8769997490731, 3, 14765079098741, 5, 3, 7, 13381044090103, 3, 5, 37, 3, 2788609059454, 7, 3, 13, 41, 3, 8488373072024, 5, 3, 4742723649369, 113, 3, 5, 19, 3, 7, 13, 3, 16242911116255, 17, 3, 17871683306157, 5, 3, 137, 16541444856873, 3, 5, 23, 3, 223780117394, 5523319196861, 3, 16204610046604, 11, 3, 7, 5, 3, 13125117596030, 163, 3, 5, 7, 3, 11, 43, 3, 4809173257290, 7518980314732, 3, 19, 5, 3, 5854696543767, 13, 3, 5, 10595582599978, 3, 1820313877078, 11090506883963, 3, 31, 7, 3, 17144373089464, 5, 3, 4250405483365, 17, 3, 5, 8726938863716, 3, 1628538020946, 107, 3, 7, 10077572817010, 3, 13, 5, 3, 5257343934768, 7, 3, 5, 18971119938205, 3, 149, 53, 3, 3790454358260]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 3247 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x3247 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 25977≤q) (hi : q<27001) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<3247+128
  omega
end PowerfulEuclid.Cube.Primitive
