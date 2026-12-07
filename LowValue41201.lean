import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17984072078185,51955548365416,36629074868711,33310545574890]
private def r41201 : RootData:=⟨41201,17984072078185⟩
private theorem cv41201 : Covers (41201^3) r41201.rs := r41201.cover (by unfold RootData.ok r41201; norm_num)
private theorem cover : Covers (41201^3) roots:=by
  rw [show roots=r41201.rs by decide +kernel]
  exact cv41201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41201 8362991 17984072078185=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41201 8362991 51955548365416=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41201 8362991 36629074868711=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41201 8362991 33310545574890=false := by decide +kernel
theorem low41201 : SquareGoal 41201:=by
  apply via_roots (ps:=mods) (T:=8362991) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
