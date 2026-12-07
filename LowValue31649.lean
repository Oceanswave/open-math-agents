import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[3471823690612,28229688361837,2018074242849,29683437809600]
private def r31649 : RootData:=⟨31649,3471823690612⟩
private theorem cv31649 : Covers (31649^3) r31649.rs := r31649.cover (by unfold RootData.ok r31649; norm_num)
private theorem cover : Covers (31649^3) roots:=by
  rw [show roots=r31649.rs by decide +kernel]
  exact cv31649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31649 5630409 3471823690612=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31649 5630409 28229688361837=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31649 5630409 2018074242849=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31649 5630409 29683437809600=false := by decide +kernel
theorem low31649 : SquareGoal 31649:=by
  apply via_roots (ps:=mods) (T:=5630409) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
