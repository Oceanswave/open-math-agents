import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [248185220415, 3, 5, 23, 3, 67, 156801690284, 3, 50191583865, 19, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 37, 107445803507, 3, 71, 245608480659, 3, 11, 5, 3, 17, 342975441861, 3, 5, 224967247904, 3, 31, 208316764245, 3, 171973760739, 7, 3, 390941895859, 5, 3, 15953419873, 248368754048, 3, 5, 11, 3, 202128224275, 291271734689, 3, 7, 202333504820, 3, 104440895752, 5, 3, 11, 7, 3, 5, 17, 3, 82109105026, 13, 3, 346330338914, 330757180067, 3, 43, 5, 3, 7, 59, 3, 5, 111726028859, 3, 17, 7, 3, 429843335438, 29, 3, 133135132924, 5, 3, 110766456168, 47, 3, 5, 334487210030, 3, 7, 53, 3, 41, 89, 3, 478722651832, 5, 3, 19, 13, 3, 5, 49839873574, 3, 400403141358, 307326145980, 3, 29, 11, 3, 7, 5, 3, 279498215048, 323975231182, 3, 5, 7, 3, 11, 79, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 891 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x891 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 7129≤q) (hi : q<8153) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<891+128
  omega
end PowerfulEuclid.Cube.Primitive
