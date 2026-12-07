import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[3163835174609,25424220535424,16325925017050,12262130692983]
private def r30577 : RootData:=⟨30577,3163835174609⟩
private theorem cv30577 : Covers (30577^3) r30577.rs := r30577.cover (by unfold RootData.ok r30577; norm_num)
private theorem cover : Covers (30577^3) roots:=by
  rw [show roots=r30577.rs by decide +kernel]
  exact cv30577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30577 5346779 3163835174609=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30577 5346779 25424220535424=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30577 5346779 16325925017050=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30577 5346779 12262130692983=false := by decide +kernel
theorem low30577 : SquareGoal 30577:=by
  apply via_roots (ps:=mods) (T:=5346779) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
