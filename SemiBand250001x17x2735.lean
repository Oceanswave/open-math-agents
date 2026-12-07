import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [607393907375, 7, 3, 5, 17, 3, 6679112470654, 761446178669, 3, 29, 10246278442402, 3, 8107606506101, 5, 3, 7, 13, 3, 5, 11, 3, 17, 7, 3, 3055055599411, 71, 3, 19, 5, 3, 11, 6828031797098, 3, 5, 5228821734619, 3, 7, 67, 3, 6029002991735, 149, 3, 13, 5, 3, 23, 19, 3, 5, 9176995945903, 3, 31, 11, 3, 53, 13, 3, 7, 5, 3, 59, 3715870978963, 3, 5, 7, 3, 2999056240487, 29, 3, 10488186098745, 2565394187090, 3, 17, 5, 3, 7192701844140, 43, 3, 5, 47, 3, 13, 31, 3, 19, 7, 3, 107, 5, 3, 97, 23, 3, 5, 13, 3, 11, 139, 3, 7, 37, 3, 2134679808900, 5, 3, 6249991700712, 7, 3, 5, 61, 3, 4445929631904, 4358525227482, 3, 23, 151, 3, 11306680676553, 5, 3, 7, 73, 3, 5, 89, 3, 47, 7]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2735 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2735 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 21881≤q) (hi : q<22905) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2735+128
  omega
end PowerfulEuclid.Cube.Primitive
