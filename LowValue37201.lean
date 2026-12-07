import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[42514001455200,8968998176401,28902363247458,22580636384143]
private def r37201 : RootData:=⟨37201,42514001455200⟩
private theorem cv37201 : Covers (37201^3) r37201.rs := r37201.cover (by unfold RootData.ok r37201; norm_num)
private theorem cover : Covers (37201^3) roots:=by
  rw [show roots=r37201.rs by decide +kernel]
  exact cv37201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 37201 7175165 42514001455200=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 37201 7175165 8968998176401=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 37201 7175165 28902363247458=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 37201 7175165 22580636384143=false := by decide +kernel
theorem low37201 : SquareGoal 37201:=by
  apply via_roots (ps:=mods) (T:=7175165) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
