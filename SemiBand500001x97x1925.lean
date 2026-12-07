import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [2119704324430, 19, 3, 5, 11, 3, 7, 13, 3, 3181446318592, 113, 3, 2111016289138, 5, 3, 11, 53, 3, 5, 103, 3, 3380651092345, 37, 3, 31, 3731407709577, 3, 7, 5, 3, 433811856570, 359820165436, 3, 5, 7]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨97,391944⟩ 1925 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x97x1925 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 97<q) (mod : (97*q)%16=1) (lo : 15401≤q) (hi : q<15681) : SquareGoal (97*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<1925+35
  omega
end PowerfulEuclid.Cube.Primitive
