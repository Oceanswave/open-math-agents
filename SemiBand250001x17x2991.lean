import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [7983079293917, 3, 5, 17, 3, 11, 5602910130698, 3, 2203065830494, 12273384317966, 3, 7, 5, 3, 29, 4463200684688, 3, 5, 7, 3, 13, 11520787841753, 3, 12827722282153, 8789808900145, 3, 964095589661, 5, 3, 37, 8597829303485, 3, 5, 13, 3, 43, 61, 3, 11, 7, 3, 127, 5, 3, 665696986330, 107, 3, 5, 41, 3, 9977093763009, 10123398329462, 3, 7, 17, 3, 19, 5, 3, 13, 7, 3, 5, 53, 3, 23, 37, 3, 3818967837726, 239566427331, 3, 11, 5, 3, 7, 19, 3, 5, 43, 3, 79, 7, 3, 9673471822627, 73, 3, 103, 5, 3, 41, 157, 3, 5, 11, 3, 7, 7119337862122, 3, 13, 59, 3, 29, 5, 3, 11, 17, 3, 5, 10148474293887, 3, 5587068467107, 13, 3, 19, 1642478898594, 3, 7, 5, 3, 139, 10806318494401, 3, 5, 7, 3, 97, 11, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2991 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2991 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 23929≤q) (hi : q<24953) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2991+128
  omega
end PowerfulEuclid.Cube.Primitive
