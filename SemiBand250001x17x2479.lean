import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 3947324238148, 23, 3, 5, 7, 3, 930334346611, 101, 3, 2689685816010, 11, 3, 7844909037119, 5, 3, 5916523756726, 19, 3, 5, 5488406171054, 3, 11, 37, 3, 13, 7, 3, 31, 5, 3, 43, 517605267889, 3, 5, 4235962605786, 3, 5206207374208, 13, 3, 7, 249694645507, 3, 3774704398093, 5, 3, 3403065634768, 7, 3, 5, 4821036333230, 3, 7379067306170, 47, 3, 11, 17, 3, 698084577496, 5, 3, 7, 29, 3, 5, 7652289743833, 3, 8312670122437, 7, 3, 3276116963996, 23, 3, 17, 5, 3, 98029101022, 11, 3, 5, 59, 3, 7, 103, 3, 73, 1812497277973, 3, 11, 5, 3, 29, 67, 3, 5, 5400416515912, 3, 37, 53, 3, 47, 6087139052168, 3, 7, 5, 3, 2787627467095, 17, 3, 5, 7, 3, 19, 89, 3, 2694543092902, 13, 3, 79, 5, 3, 11, 1400706854405, 3, 5, 83, 3, 5993299770616]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2479 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2479 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 19833≤q) (hi : q<20857) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2479+128
  omega
end PowerfulEuclid.Cube.Primitive
