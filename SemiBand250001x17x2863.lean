import SemiprimeSquare
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three
private def values : List ℕ := [3, 11, 5867941623590, 3, 7510397893074, 5, 3, 3611669969358, 103, 3, 5, 8225421482480, 3, 7, 6239724852352, 3, 31, 6867740646431, 3, 4001665774510, 5, 3, 7731023438122, 11, 3, 5, 29, 3, 101, 17, 3, 13, 19, 3, 7, 5, 3, 2219197314354, 3691931408030, 3, 5, 7, 3, 67, 13, 3, 17, 31, 3, 11846187228266, 5, 3, 10169049469897, 41, 3, 5, 11, 3, 7345021877925, 97, 3, 149, 7, 3, 9139398933617, 5, 3, 11, 131, 3, 5, 8155454472980, 3, 83, 12339082147267, 3, 7, 43, 3, 2448684659640, 5, 3, 7546805991808, 7, 3, 5, 12080194210813, 3, 5175674181773, 11, 3, 5220379065234, 47, 3, 41, 5, 3, 7, 11427541769763, 3, 5, 23, 3, 61, 7, 3, 8619679296029, 8302612491702, 3, 13, 5, 3, 6237851250268, 29, 3, 5, 4742569475217, 3, 7, 5803981636298, 3, 8095834939011, 11, 3, 23, 5, 3, 19]
set_option maxRecDepth 44000 in
set_option maxHeartbeats 50000000 in
private theorem run : twoBand ⟨17,4514⟩ 2863 values=true := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 44000 in
theorem semi250001x17x2863 {q : ℕ} (qp : q.Prime) (qm : q%8=1) (lt : 17<q) (mod : (17*q)%16=1) (lo : 22905≤q) (hi : q<23929) : SquareGoal (17*q) := by
  apply twoBand_sound run (by decide) qp qm lt mod (by clear mod;omega)
  change q/8<2863+128
  omega
end PowerfulEuclid.Cube.Primitive
