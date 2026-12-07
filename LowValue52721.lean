import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[130608439016875,15929782984486,87138480081752,59399741919609]
private def r52721 : RootData:=⟨52721,130608439016875⟩
private theorem cv52721 : Covers (52721^3) r52721.rs := r52721.cover (by unfold RootData.ok r52721; norm_num)
private theorem cover : Covers (52721^3) roots:=by
  rw [show roots=r52721.rs by decide +kernel]
  exact cv52721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52721 12105297 130608439016875=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52721 12105297 15929782984486=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52721 12105297 87138480081752=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52721 12105297 59399741919609=false := by decide +kernel
theorem low52721 : SquareGoal 52721:=by
  apply via_roots (ps:=mods) (T:=12105297) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
