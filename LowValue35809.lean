import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10007568658746,35909756321383,44577837873932,1339487106197]
private def r35809 : RootData:=⟨35809,10007568658746⟩
private theorem cv35809 : Covers (35809^3) r35809.rs := r35809.cover (by unfold RootData.ok r35809; norm_num)
private theorem cover : Covers (35809^3) roots:=by
  rw [show roots=r35809.rs by decide +kernel]
  exact cv35809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35809 6776232 10007568658746=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35809 6776232 35909756321383=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35809 6776232 44577837873932=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35809 6776232 1339487106197=false := by decide +kernel
theorem low35809 : SquareGoal 35809:=by
  apply via_roots (ps:=mods) (T:=6776232) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
