import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[32073057730416,80976865952561,21443428258390,91606495424587]
private def r48353 : RootData:=⟨48353,32073057730416⟩
private theorem cv48353 : Covers (48353^3) r48353.rs := r48353.cover (by unfold RootData.ok r48353; norm_num)
private theorem cover : Covers (48353^3) roots:=by
  rw [show roots=r48353.rs by decide +kernel]
  exact cv48353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48353 10632493 32073057730416=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48353 10632493 80976865952561=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48353 10632493 21443428258390=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48353 10632493 91606495424587=false := by decide +kernel
theorem low48353 : SquareGoal 48353:=by
  apply via_roots (ps:=mods) (T:=10632493) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
