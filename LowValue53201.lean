import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[92390707119593,58186551760008,24419442062694,126157816816907]
private def r53201 : RootData:=⟨53201,92390707119593⟩
private theorem cv53201 : Covers (53201^3) r53201.rs := r53201.cover (by unfold RootData.ok r53201; norm_num)
private theorem cover : Covers (53201^3) roots:=by
  rw [show roots=r53201.rs by decide +kernel]
  exact cv53201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53201 12270992 92390707119593=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53201 12270992 58186551760008=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53201 12270992 24419442062694=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53201 12270992 126157816816907=false := by decide +kernel
theorem low53201 : SquareGoal 53201:=by
  apply via_roots (ps:=mods) (T:=12270992) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
