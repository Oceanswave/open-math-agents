import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 29750626881, 219488854206, 3, 17, 5, 3, 61, 31, 3, 5, 11, 3, 7, 85153056985, 3, 23, 79, 3, 5841592575, 5, 3, 11, 19, 3, 5, 59, 3, 213153407087, 175162325628, 3, 205175796032, 133510478872, 3, 7, 5, 3, 37, 13, 3, 5, 7, 3, 248705147526, 11, 3, 5771003241, 271695153368, 3, 73, 5, 3, 271804416108, 157299219744, 3, 5, 63456883695, 3, 93208152653, 116742003219, 3, 19, 7, 3, 13, 5, 3, 29, 61, 3, 5, 243176074272, 3, 130125527801, 37, 3, 7, 11, 3, 61210535187, 5, 3, 208153264805, 7, 3, 5, 41476557705, 3, 11, 17, 3, 205113965196, 190985967709, 3, 25510350213, 5, 3, 7, 83, 3, 5, 31, 3, 13, 7, 3, 17, 313903511128, 3, 114654961844, 5, 3, 197040236061, 43, 3, 5, 13, 3, 7, 109071918459, 3, 11, 73, 3, 47, 5, 3, 150452056594]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 763 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x41x763 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 6105≤q) (hi : q<7129) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<763+128
  omega
end PowerfulEuclid.Cube.Primitive
