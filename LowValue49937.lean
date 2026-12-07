import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[106789779571776,17738315528177,73854043875507,50674051224446]
private def r49937 : RootData:=⟨49937,106789779571776⟩
private theorem cv49937 : Covers (49937^3) r49937.rs := r49937.cover (by unfold RootData.ok r49937; norm_num)
private theorem cover : Covers (49937^3) roots:=by
  rw [show roots=r49937.rs by decide +kernel]
  exact cv49937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49937 11159215 106789779571776=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49937 11159215 17738315528177=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49937 11159215 73854043875507=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49937 11159215 50674051224446=false := by decide +kernel
theorem low49937 : SquareGoal 49937:=by
  apply via_roots (ps:=mods) (T:=11159215) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
