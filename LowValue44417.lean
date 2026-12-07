import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[509387991555,87119573868158,60112647696953,27516314162760]
private def r44417 : RootData:=⟨44417,509387991555⟩
private theorem cv44417 : Covers (44417^3) r44417.rs := r44417.cover (by unfold RootData.ok r44417; norm_num)
private theorem cover : Covers (44417^3) roots:=by
  rw [show roots=r44417.rs by decide +kernel]
  exact cv44417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44417 9361034 509387991555=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44417 9361034 87119573868158=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44417 9361034 60112647696953=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44417 9361034 27516314162760=false := by decide +kernel
theorem low44417 : SquareGoal 44417:=by
  apply via_roots (ps:=mods) (T:=9361034) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
