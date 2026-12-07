import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 5, 21667485412040, 3, 31970395484835, 11, 3, 44480746248019, 7, 3, 39522498600102, 5, 3, 13, 37, 3, 5, 35377127234045, 3, 23036200189529, 43, 3, 7, 23, 3, 103, 5, 3, 163, 7, 3, 5, 29, 3, 19994012223962, 2410832808584, 3, 131, 11]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨41,22629⟩ 4597 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x41x4597 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 41<q) (mod : (41*q)%16=1) (lo : 36777≤q) (hi : q<37089) : SquareGoal (41*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<4597+39
  omega
end PowerfulEuclid.Cube.Primitive
