import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[46885997026960,21516877787313,63807339024198,4595535790075]
private def r40897 : RootData:=⟨40897,46885997026960⟩
private theorem cv40897 : Covers (40897^3) r40897.rs := r40897.cover (by unfold RootData.ok r40897; norm_num)
private theorem cover : Covers (40897^3) roots:=by
  rw [show roots=r40897.rs by decide +kernel]
  exact cv40897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40897 8270603 46885997026960=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40897 8270603 21516877787313=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40897 8270603 63807339024198=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40897 8270603 4595535790075=false := by decide +kernel
theorem low40897 : SquareGoal 40897:=by
  apply via_roots (ps:=mods) (T:=8270603) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
