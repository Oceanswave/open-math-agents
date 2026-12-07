import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24545424802402,13391018178399,4586242558238,33350200422563]
private def r33601 : RootData:=⟨33601,24545424802402⟩
private theorem cv33601 : Covers (33601^3) r33601.rs := r33601.cover (by unfold RootData.ok r33601; norm_num)
private theorem cover : Covers (33601^3) roots:=by
  rw [show roots=r33601.rs by decide +kernel]
  exact cv33601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33601 6159256 24545424802402=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33601 6159256 13391018178399=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33601 6159256 4586242558238=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33601 6159256 33350200422563=false := by decide +kernel
theorem low33601 : SquareGoal 33601:=by
  apply via_roots (ps:=mods) (T:=6159256) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
