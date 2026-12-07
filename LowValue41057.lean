import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10866756020259,58342094791934,36753966345194,32454884466999]
private def r41057 : RootData:=⟨41057,10866756020259⟩
private theorem cv41057 : Covers (41057^3) r41057.rs := r41057.cover (by unfold RootData.ok r41057; norm_num)
private theorem cover : Covers (41057^3) roots:=by
  rw [show roots=r41057.rs by decide +kernel]
  exact cv41057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41057 8319185 10866756020259=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41057 8319185 58342094791934=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41057 8319185 36753966345194=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41057 8319185 32454884466999=false := by decide +kernel
theorem low41057 : SquareGoal 41057:=by
  apply via_roots (ps:=mods) (T:=8319185) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
