import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [15352436167590, 109, 3, 8130588559165, 5, 3, 23, 89, 3, 5, 14892203029888, 3, 37, 989595990404, 3, 5160292807522, 7, 3, 9142934764346, 5, 3, 7660267630023, 13, 3, 5, 5666175911071, 3, 1864173770100, 17, 3, 7, 11, 3, 151, 5, 3, 43, 7, 3, 5, 127, 3, 11, 41, 3, 17, 3554427164799, 3, 13, 5, 3, 7, 23, 3, 5, 67, 3, 153927213011, 7, 3, 29, 13, 3, 15485645160996, 5, 3, 83, 71, 3, 5, 31, 3, 7, 4847228229648, 3, 11, 4189555858768, 3, 4338506153153, 5, 3, 2184119219868, 6016585389529, 3, 5, 8416697138647, 3, 13, 4041232342183, 3, 971952535164, 61, 3, 7, 5, 3, 17, 11, 3, 5, 7, 3, 73, 149, 3, 7527950653669, 6856632699712, 3, 11, 5, 3, 41531928761, 5787974226035, 3, 5, 13916861929605, 3, 10429196410111, 19, 3, 1857308065950, 7, 3, 37, 5, 3, 13, 1797192497452]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 3119 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x3119 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 24953≤q) (hi : q<25977) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<3119+128
  omega
end PowerfulEuclid.Cube.Primitive
