import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 7, 11, 3, 112848780, 1515860508, 3, 336311035, 5, 3, 17, 1002032394, 3, 5, 19, 3, 1369761798, 1228855626, 3, 13]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨1153,478878826⟩ 145 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi500001x1153x145 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 1153<q) (mod : (1153*q)%16=1) (lo : 1161≤q) (hi : q<1321) : SquareGoal (1153*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<145+20
  omega
end PowerfulEuclid.Cube.Primitive
