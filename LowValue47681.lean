import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12625889592150,95775803530091,2673470367440,105728222754801]
private def r47681 : RootData:=⟨47681,12625889592150⟩
private theorem cv47681 : Covers (47681^3) r47681.rs := r47681.cover (by unfold RootData.ok r47681; norm_num)
private theorem cover : Covers (47681^3) roots:=by
  rw [show roots=r47681.rs by decide +kernel]
  exact cv47681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47681 10411613 12625889592150=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47681 10411613 95775803530091=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47681 10411613 2673470367440=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47681 10411613 105728222754801=false := by decide +kernel
theorem low47681 : SquareGoal 47681:=by
  apply via_roots (ps:=mods) (T:=10411613) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
