import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[66738167017084,75310549852149,48641818355688,93406898513545]
private def r52177 : RootData:=⟨52177,66738167017084⟩
private theorem cv52177 : Covers (52177^3) r52177.rs := r52177.cover (by unfold RootData.ok r52177; norm_num)
private theorem cover : Covers (52177^3) roots:=by
  rw [show roots=r52177.rs by decide +kernel]
  exact cv52177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 52177 11918419 66738167017084=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 52177 11918419 75310549852149=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 52177 11918419 48641818355688=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 52177 11918419 93406898513545=false := by decide +kernel
theorem low52177 : SquareGoal 52177:=by
  apply via_roots (ps:=mods) (T:=11918419) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
