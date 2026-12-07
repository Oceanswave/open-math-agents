import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [2026417930784, 3, 4964572477667, 7, 3, 7096944281523, 5, 3, 1363051096028, 9138154378760, 3, 5, 23, 3, 13, 11, 3, 7, 3444912748431, 3, 6835117141930, 5, 3, 53, 7, 3, 5, 13, 3, 641718947741, 17, 3, 43, 5612571910573, 3, 23, 5, 3, 7, 7572034106815, 3, 5, 8953312690510, 3, 127, 7, 3, 17, 11, 3, 29, 5, 3, 13, 61, 3, 5, 1614233014540, 3, 7, 19, 3, 131, 41, 3, 4620157470850, 5, 3, 5870471408908, 79, 3, 5, 2245705425576, 3, 89, 43, 3, 109, 9010661110554, 3, 7, 5, 3, 8389607380678, 908668083634, 3, 5, 7, 3, 3567356081742, 1282947481923, 3, 11, 4642073083058, 3, 4161288404939, 5, 3, 17, 1978913005609, 3, 5, 6528319642104, 3, 23, 13, 3, 8492521996771, 7, 3, 261415682580, 5, 3, 47, 11, 3, 5, 19, 3, 113, 7536789161374, 3, 7, 3331735907194, 3, 11, 5, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2607 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2607 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 20857≤q) (hi : q<21881) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2607+128
  omega
end PowerfulEuclid.Cube.Primitive
