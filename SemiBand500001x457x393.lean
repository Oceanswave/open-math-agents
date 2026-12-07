import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [5, 3, 29, 1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨457,30275086⟩ 393 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x457x393 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 457<q) (mod : (457*q)%16=1) (lo : 3145≤q) (hi : q<3329) : SquareGoal (457*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<393+23
  omega
end PowerfulEuclid.Cube.Primitive
