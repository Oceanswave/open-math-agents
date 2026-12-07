import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[20131756994019,24203795849438,30751110609992,13584442233465]
private def r35393 : RootData:=⟨35393,20131756994019⟩
private theorem cv35393 : Covers (35393^3) r35393.rs := r35393.cover (by unfold RootData.ok r35393; norm_num)
private theorem cover : Covers (35393^3) roots:=by
  rw [show roots=r35393.rs by decide +kernel]
  exact cv35393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35393 6658494 20131756994019=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35393 6658494 24203795849438=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35393 6658494 30751110609992=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35393 6658494 13584442233465=false := by decide +kernel
theorem low35393 : SquareGoal 35393:=by
  apply via_roots (ps:=mods) (T:=6658494) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
