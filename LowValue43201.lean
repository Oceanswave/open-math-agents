import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17161197363736,63465969485865,3051939908300,77575226941301]
private def r43201 : RootData:=⟨43201,17161197363736⟩
private theorem cv43201 : Covers (43201^3) r43201.rs := r43201.cover (by unfold RootData.ok r43201; norm_num)
private theorem cover : Covers (43201^3) roots:=by
  rw [show roots=r43201.rs by decide +kernel]
  exact cv43201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43201 8979263 17161197363736=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43201 8979263 63465969485865=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43201 8979263 3051939908300=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43201 8979263 77575226941301=false := by decide +kernel
theorem low43201 : SquareGoal 43201:=by
  apply via_roots (ps:=mods) (T:=8979263) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
