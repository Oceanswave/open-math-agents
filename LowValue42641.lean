import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[60941254696085,16590951684636,73542802236057,3989404144664]
private def r42641 : RootData:=⟨42641,60941254696085⟩
private theorem cv42641 : Covers (42641^3) r42641.rs := r42641.cover (by unfold RootData.ok r42641; norm_num)
private theorem cover : Covers (42641^3) roots:=by
  rw [show roots=r42641.rs by decide +kernel]
  exact cv42641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42641 8805237 60941254696085=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42641 8805237 16590951684636=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42641 8805237 73542802236057=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42641 8805237 3989404144664=false := by decide +kernel
theorem low42641 : SquareGoal 42641:=by
  apply via_roots (ps:=mods) (T:=8805237) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
