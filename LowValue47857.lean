import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[57106845256020,52499680475773,85743898427726,23862627304067]
private def r47857 : RootData:=⟨47857,57106845256020⟩
private theorem cv47857 : Covers (47857^3) r47857.rs := r47857.cover (by unfold RootData.ok r47857; norm_num)
private theorem cover : Covers (47857^3) roots:=by
  rw [show roots=r47857.rs by decide +kernel]
  exact cv47857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 47857 10469313 57106845256020=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 47857 10469313 52499680475773=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 47857 10469313 85743898427726=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 47857 10469313 23862627304067=false := by decide +kernel
theorem low47857 : SquareGoal 47857:=by
  apply via_roots (ps:=mods) (T:=10469313) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
