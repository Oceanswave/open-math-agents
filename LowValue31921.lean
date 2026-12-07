import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12834689355797,2112108775502,20237658355798,27235050418462,30413801867459,19691221287164,5290860224499,12288252287163,2502306115413,24305636178079,9905275115414,16902667178078,8220274464882,30023604527548,15623243464883,22620635527547]
private def r137 : RootData:=⟨137,1992655⟩
private theorem cv137 : Covers (137^3) r137.rs := r137.cover (by unfold RootData.ok r137; norm_num)
private def r233 : RootData:=⟨233,1620736⟩
private theorem cv233 : Covers (233^3) r233.rs := r233.cover (by unfold RootData.ok r233; norm_num)
private theorem cover : Covers (31921^3) roots:=by
  rw [show roots=compose (137^3) (233^3) r137.rs r233.rs by decide +kernel,show 31921^3=137^3*233^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv137 cv233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31921 5703149 12834689355797=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31921 5703149 2112108775502=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31921 5703149 20237658355798=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31921 5703149 27235050418462=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 31921 5703149 30413801867459=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 31921 5703149 19691221287164=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 31921 5703149 5290860224499=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 31921 5703149 12288252287163=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 31921 5703149 2502306115413=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 31921 5703149 24305636178079=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 31921 5703149 9905275115414=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 31921 5703149 16902667178078=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 31921 5703149 8220274464882=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 31921 5703149 30023604527548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 31921 5703149 15623243464883=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 31921 5703149 22620635527547=false := by decide +kernel
theorem low31921 : SquareGoal 31921:=by
  apply via_roots (ps:=mods) (T:=5703149) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
end PowerfulEuclid.Cube.Primitive.Masks
