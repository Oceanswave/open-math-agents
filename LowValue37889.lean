import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12524142216879,41868409009490,38023959659668,16368591566701]
private def r37889 : RootData:=⟨37889,12524142216879⟩
private theorem cv37889 : Covers (37889^3) r37889.rs := r37889.cover (by unfold RootData.ok r37889; norm_num)
private theorem cover : Covers (37889^3) roots:=by
  rw [show roots=r37889.rs by decide +kernel]
  exact cv37889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37889 7375130 12524142216879=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37889 7375130 41868409009490=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37889 7375130 38023959659668=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37889 7375130 16368591566701=false := by decide +kernel
theorem low37889 : SquareGoal 37889:=by
  apply via_roots (ps:=mods) (T:=7375130) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
