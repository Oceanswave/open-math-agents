import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[3979223096406,129994858563403,131802065407431,2172016252378]
private def r51169 : RootData:=⟨51169,3979223096406⟩
private theorem cv51169 : Covers (51169^3) r51169.rs := r51169.cover (by unfold RootData.ok r51169; norm_num)
private theorem cover : Covers (51169^3) roots:=by
  rw [show roots=r51169.rs by decide +kernel]
  exact cv51169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51169 11574717 3979223096406=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51169 11574717 129994858563403=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51169 11574717 131802065407431=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51169 11574717 2172016252378=false := by decide +kernel
theorem low51169 : SquareGoal 51169:=by
  apply via_roots (ps:=mods) (T:=11574717) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
