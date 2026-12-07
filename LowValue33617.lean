import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36360435044439,1630227051674,6355111903336,31635550192777]
private def r33617 : RootData:=⟨33617,36360435044439⟩
private theorem cv33617 : Covers (33617^3) r33617.rs := r33617.cover (by unfold RootData.ok r33617; norm_num)
private theorem cover : Covers (33617^3) roots:=by
  rw [show roots=r33617.rs by decide +kernel]
  exact cv33617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33617 6163656 36360435044439=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33617 6163656 1630227051674=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33617 6163656 6355111903336=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33617 6163656 31635550192777=false := by decide +kernel
theorem low33617 : SquareGoal 33617:=by
  apply via_roots (ps:=mods) (T:=6163656) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
