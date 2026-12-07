import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[19477653079847,25522601045162,17909716416207,27090537708802]
private def r35569 : RootData:=⟨35569,19477653079847⟩
private theorem cv35569 : Covers (35569^3) r35569.rs := r35569.cover (by unfold RootData.ok r35569; norm_num)
private theorem cover : Covers (35569^3) roots:=by
  rw [show roots=r35569.rs by decide +kernel]
  exact cv35569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35569 6708222 19477653079847=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35569 6708222 25522601045162=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35569 6708222 17909716416207=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35569 6708222 27090537708802=false := by decide +kernel
theorem low35569 : SquareGoal 35569:=by
  apply via_roots (ps:=mods) (T:=6708222) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
