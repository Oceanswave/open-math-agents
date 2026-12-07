import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[30346236013467,18396886850422,24900492030129,23842630833760]
private def r36529 : RootData:=⟨36529,30346236013467⟩
private theorem cv36529 : Covers (36529^3) r36529.rs := r36529.cover (by unfold RootData.ok r36529; norm_num)
private theorem cover : Covers (36529^3) roots:=by
  rw [show roots=r36529.rs by decide +kernel]
  exact cv36529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36529 6981627 30346236013467=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36529 6981627 18396886850422=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36529 6981627 24900492030129=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36529 6981627 23842630833760=false := by decide +kernel
theorem low36529 : SquareGoal 36529:=by
  apply via_roots (ps:=mods) (T:=6981627) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
