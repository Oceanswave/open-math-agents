import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [1814617520812, 3, 11, 1005947862551, 3, 1345595821737, 29, 3, 7, 5, 3, 19, 59, 3, 5, 7, 3, 31, 83, 3, 107, 23, 3, 2964651556611, 5, 3, 43, 161533028200, 3, 5, 19, 3, 2440673673952, 17, 3, 11, 7, 3, 738474570195, 5, 3, 13, 101, 3, 5, 2969414118429, 3, 79, 31, 3, 7, 751306920421, 3, 2309005158840, 5, 3, 1920922600123, 7, 3, 5, 2269793729117, 3, 67, 500576010870, 3, 2396353920890, 3243036224168, 3, 11, 5, 3, 7, 2859303588389, 3, 5, 3200545822958, 3, 529186298233, 7, 3, 13, 2871895661603, 3, 1504317861287, 5, 3, 2119704324430, 19, 3, 5, 11, 3, 7, 13, 3, 3181446318592, 113, 3, 2111016289138, 5, 3, 11, 53, 3, 5, 103, 3, 3380651092345, 37, 3, 31, 3731407709577, 3, 7, 5, 3, 433811856570, 359820165436, 3, 5, 7, 3, 29, 11, 3, 19, 79, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 1839 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x1839 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 14713≤q) (hi : q<15737) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<1839+128
  omega
end PowerfulEuclid.Cube.Primitive
