import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨1193,112848780⟩ 150 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi500001x1193x150 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1193<q) (mod : (1193*q)%16=1) (lo : 1201≤q) (hi : q<1281) : SquareGoal (1193*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<150+10
  omega
end PowerfulEuclid.Cube.Primitive
