import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[102250684070938,48598451529399,40194108848241,110655026752096]
private def r53233 : RootData:=⟨53233,102250684070938⟩
private theorem cv53233 : Covers (53233^3) r53233.rs := r53233.cover (by unfold RootData.ok r53233; norm_num)
private theorem cover : Covers (53233^3) roots:=by
  rw [show roots=r53233.rs by decide +kernel]
  exact cv53233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53233 12282065 102250684070938=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53233 12282065 48598451529399=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53233 12282065 40194108848241=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53233 12282065 110655026752096=false := by decide +kernel
theorem low53233 : SquareGoal 53233:=by
  apply via_roots (ps:=mods) (T:=12282065) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
