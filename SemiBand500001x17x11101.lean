import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 360911804720325, 5, 3, 73, 23, 3, 5, 260097029073931, 3, 103, 26622590737835, 3, 11, 7, 3, 101834736579128, 5, 3, 17, 343365760261005, 3, 5, 142163827734562, 3, 373633041357056, 98980104361917, 3, 7, 344390975467239, 3, 451145056808805, 5, 3, 229, 7, 3, 5, 699148240930793, 3, 19, 126591739156867, 3, 557587716745664, 163, 3, 11, 5, 3, 7, 484763914609875, 3, 5, 17, 3, 31, 7, 3, 623691461715639, 19, 3, 13, 5, 3, 179, 321503649230969, 3, 5, 11, 3, 7, 139, 3, 188606285735325, 13, 3, 445864704127220, 5, 3]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 11101 values=true := by decide +kernel
set_option maxRecDepth 44000 in
theorem semi500001x17x11101 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 88809≤q) (hi : q<89441) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by omega)
  change q/8<11101+79
  omega
end PowerfulEuclid.Cube.Primitive
