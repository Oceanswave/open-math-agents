import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[9367106126869,74528263011564,51216985587452,32678383550981]
private def r43777 : RootData:=⟨43777,9367106126869⟩
private theorem cv43777 : Covers (43777^3) r43777.rs := r43777.cover (by unfold RootData.ok r43777; norm_num)
private theorem cover : Covers (43777^3) roots:=by
  rw [show roots=r43777.rs by decide +kernel]
  exact cv43777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43777 9159441 9367106126869=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43777 9159441 74528263011564=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43777 9159441 51216985587452=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43777 9159441 32678383550981=false := by decide +kernel
theorem low43777 : SquareGoal 43777:=by
  apply via_roots (ps:=mods) (T:=9159441) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
