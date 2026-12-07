import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 29648458307, 5, 3, 36093871191, 67, 3, 5, 71149794138, 3, 7, 13, 3, 29, 68000381689, 3, 23, 5, 3, 43, 11, 3, 5, 41, 3, 2122228783, 16478757056, 3, 86218222387, 31, 3, 7, 5, 3, 89111351754, 100413825589, 3, 5, 7, 3, 19, 17, 3, 20156226798, 10526599101, 3, 33348605278, 5, 3, 47, 13, 3, 5, 11, 3, 64675914480, 59, 3, 17, 7, 3, 85232491520, 5, 3, 11, 111139029861, 3, 5, 6901691548, 3, 121341237805, 29, 3, 7, 71, 3, 13, 5, 3, 1439352045, 7, 3, 5, 77472330299, 3, 23, 11, 3, 5490723765, 13, 3, 31, 5, 3, 7, 104485485372, 3, 5, 120938186628, 3, 29, 7, 3, 58689256124, 137155328729, 3, 49964544367, 5, 3, 17, 73, 3, 5, 53, 3, 7, 19, 3, 10547931212, 11, 3, 113867540281, 5, 3, 112682169879, 104182177374, 3, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨73,91625⟩ 556 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x73x556 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 73<q) (mod : (73*q)%16=1) (lo : 4449≤q) (hi : q<5473) : SquareGoal (73*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<556+128
  omega
end PowerfulEuclid.Cube.Primitive
