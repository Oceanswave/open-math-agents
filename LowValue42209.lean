import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11568424800556,63631116134773,19725851575970,55473689359359]
private def r42209 : RootData:=⟨42209,11568424800556⟩
private theorem cv42209 : Covers (42209^3) r42209.rs := r42209.cover (by unfold RootData.ok r42209; norm_num)
private theorem cover : Covers (42209^3) roots:=by
  rw [show roots=r42209.rs by decide +kernel]
  exact cv42209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42209 8671766 11568424800556=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42209 8671766 63631116134773=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42209 8671766 19725851575970=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42209 8671766 55473689359359=false := by decide +kernel
theorem low42209 : SquareGoal 42209:=by
  apply via_roots (ps:=mods) (T:=8671766) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
