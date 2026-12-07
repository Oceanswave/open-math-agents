import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[84349994707909,68274320537212,41444686529098,111179628716023]
private def r53441 : RootData:=⟨53441,84349994707909⟩
private theorem cv53441 : Covers (53441^3) r53441.rs := r53441.cover (by unfold RootData.ok r53441; norm_num)
private theorem cover : Covers (53441^3) roots:=by
  rw [show roots=r53441.rs by decide +kernel]
  exact cv53441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53441 12354121 84349994707909=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53441 12354121 68274320537212=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53441 12354121 41444686529098=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53441 12354121 111179628716023=false := by decide +kernel
theorem low53441 : SquareGoal 53441:=by
  apply via_roots (ps:=mods) (T:=12354121) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
