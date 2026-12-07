import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[12674556608416,15779077117473,13601873040254,14851760685635]
private def r30529 : RootData:=⟨30529,12674556608416⟩
private theorem cv30529 : Covers (30529^3) r30529.rs := r30529.cover (by unfold RootData.ok r30529; norm_num)
private theorem cover : Covers (30529^3) roots:=by
  rw [show roots=r30529.rs by decide +kernel]
  exact cv30529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30529 5334194 12674556608416=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30529 5334194 15779077117473=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30529 5334194 13601873040254=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30529 5334194 14851760685635=false := by decide +kernel
theorem low30529 : SquareGoal 30529:=by
  apply via_roots (ps:=mods) (T:=5334194) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
