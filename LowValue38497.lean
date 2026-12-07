import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20623363877151,33851316539466,44695452690130,9779227726487,23201969250007,36429921912322,47274058062986,12357833099343,30057408277777,43285360940092,54129497090756,19213272127113,13767924849381,26995877511696,37840013662360,2923788698717]
private def r137 : RootData:=⟨137,1992655⟩
private theorem cv137 : Covers (137^3) r137.rs := r137.cover (by unfold RootData.ok r137; norm_num)
private def r281 : RootData:=⟨281,1340430⟩
private theorem cv281 : Covers (281^3) r281.rs := r281.cover (by unfold RootData.ok r281; norm_num)
private theorem cover : Covers (38497^3) roots:=by
  rw [show roots=compose (137^3) (281^3) r137.rs r281.rs by decide +kernel,show 38497^3=137^3*281^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv137 cv281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38497 7553362 20623363877151=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38497 7553362 33851316539466=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38497 7553362 44695452690130=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38497 7553362 9779227726487=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 38497 7553362 23201969250007=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 38497 7553362 36429921912322=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 38497 7553362 47274058062986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 38497 7553362 12357833099343=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 38497 7553362 30057408277777=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 38497 7553362 43285360940092=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 38497 7553362 54129497090756=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 38497 7553362 19213272127113=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 38497 7553362 13767924849381=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 38497 7553362 26995877511696=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 38497 7553362 37840013662360=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 38497 7553362 2923788698717=false := by decide +kernel
theorem low38497 : SquareGoal 38497:=by
  apply via_roots (ps:=mods) (T:=7553362) (by decide) (by decide) (by decide) cover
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
