import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[98410821979144,35940643856169,120835353376213,13516112459100]
private def r51217 : RootData:=⟨51217,98410821979144⟩
private theorem cv51217 : Covers (51217^3) r51217.rs := r51217.cover (by unfold RootData.ok r51217; norm_num)
private theorem cover : Covers (51217^3) roots:=by
  rw [show roots=r51217.rs by decide +kernel]
  exact cv51217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51217 11591007 98410821979144=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51217 11591007 35940643856169=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51217 11591007 120835353376213=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51217 11591007 13516112459100=false := by decide +kernel
theorem low51217 : SquareGoal 51217:=by
  apply via_roots (ps:=mods) (T:=11591007) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
