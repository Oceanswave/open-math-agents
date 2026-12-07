import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1528974601426,77584838329663,25701110613057,53412702318032]
private def r42929 : RootData:=⟨42929,1528974601426⟩
private theorem cv42929 : Covers (42929^3) r42929.rs := r42929.cover (by unfold RootData.ok r42929; norm_num)
private theorem cover : Covers (42929^3) roots:=by
  rw [show roots=r42929.rs by decide +kernel]
  exact cv42929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42929 8894594 1528974601426=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42929 8894594 77584838329663=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42929 8894594 25701110613057=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42929 8894594 53412702318032=false := by decide +kernel
theorem low42929 : SquareGoal 42929:=by
  apply via_roots (ps:=mods) (T:=8894594) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
