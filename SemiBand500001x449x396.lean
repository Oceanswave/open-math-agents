import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [1669006484, 3, 5, 31, 3, 8955122065, 11698901012, 3, 53, 7, 3, 16684867651, 5, 3, 17, 11, 3, 5, 8560786309, 3, 1208188061, 47, 3, 7, 6958106859, 3, 11, 5]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨449,64726166⟩ 396 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x449x396 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 449<q) (mod : (449*q)%16=1) (lo : 3169≤q) (hi : q<3393) : SquareGoal (449*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<396+28
  omega
end PowerfulEuclid.Cube.Primitive
