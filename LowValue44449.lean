import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[85083783403995,2734710446854,72297031303604,15521462547245]
private def r44449 : RootData:=⟨44449,85083783403995⟩
private theorem cv44449 : Covers (44449^3) r44449.rs := r44449.cover (by unfold RootData.ok r44449; norm_num)
private theorem cover : Covers (44449^3) roots:=by
  rw [show roots=r44449.rs by decide +kernel]
  exact cv44449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44449 9371152 85083783403995=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44449 9371152 2734710446854=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44449 9371152 72297031303604=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44449 9371152 15521462547245=false := by decide +kernel
theorem low44449 : SquareGoal 44449:=by
  apply via_roots (ps:=mods) (T:=9371152) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
