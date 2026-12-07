import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[75124241317562,18014081828727,58305619783047,34832703363242]
private def r45329 : RootData:=⟨45329,75124241317562⟩
private theorem cv45329 : Covers (45329^3) r45329.rs := r45329.cover (by unfold RootData.ok r45329; norm_num)
private theorem cover : Covers (45329^3) roots:=by
  rw [show roots=r45329.rs by decide +kernel]
  exact cv45329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45329 9650819 75124241317562=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45329 9650819 18014081828727=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45329 9650819 58305619783047=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45329 9650819 34832703363242=false := by decide +kernel
theorem low45329 : SquareGoal 45329:=by
  apply via_roots (ps:=mods) (T:=9650819) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
