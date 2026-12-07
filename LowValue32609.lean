import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14993638684666,19681039757863,21205372129914,13469306312615]
private def r32609 : RootData:=⟨32609,14993638684666⟩
private theorem cv32609 : Covers (32609^3) r32609.rs := r32609.cover (by unfold RootData.ok r32609; norm_num)
private theorem cover : Covers (32609^3) roots:=by
  rw [show roots=r32609.rs by decide +kernel]
  exact cv32609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 32609 5888520 14993638684666=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 32609 5888520 19681039757863=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 32609 5888520 21205372129914=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 32609 5888520 13469306312615=false := by decide +kernel
theorem low32609 : SquareGoal 32609:=by
  apply via_roots (ps:=mods) (T:=5888520) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
