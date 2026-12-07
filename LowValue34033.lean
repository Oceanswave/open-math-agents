import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[27215021611805,12203533502132,24051606969964,15366948143973]
private def r34033 : RootData:=⟨34033,27215021611805⟩
private theorem cv34033 : Covers (34033^3) r34033.rs := r34033.cover (by unfold RootData.ok r34033; norm_num)
private theorem cover : Covers (34033^3) roots:=by
  rw [show roots=r34033.rs by decide +kernel]
  exact cv34033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34033 6278419 27215021611805=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34033 6278419 12203533502132=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34033 6278419 24051606969964=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34033 6278419 15366948143973=false := by decide +kernel
theorem low34033 : SquareGoal 34033:=by
  apply via_roots (ps:=mods) (T:=6278419) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
