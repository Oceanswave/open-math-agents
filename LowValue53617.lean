import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[84831181863397,69306041572716,125613599284358,28523624151755]
private def r53617 : RootData:=⟨53617,84831181863397⟩
private theorem cv53617 : Covers (53617^3) r53617.rs := r53617.cover (by unfold RootData.ok r53617; norm_num)
private theorem cover : Covers (53617^3) roots:=by
  rw [show roots=r53617.rs by decide +kernel]
  exact cv53617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53617 12415201 84831181863397=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53617 12415201 69306041572716=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53617 12415201 125613599284358=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53617 12415201 28523624151755=false := by decide +kernel
theorem low53617 : SquareGoal 53617:=by
  apply via_roots (ps:=mods) (T:=12415201) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
