import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10592556269206,102345179939547,100185601879040,12752134329713]
private def r48337 : RootData:=⟨48337,10592556269206⟩
private theorem cv48337 : Covers (48337^3) r48337.rs := r48337.cover (by unfold RootData.ok r48337; norm_num)
private theorem cover : Covers (48337^3) roots:=by
  rw [show roots=r48337.rs by decide +kernel]
  exact cv48337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48337 10627216 10592556269206=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48337 10627216 102345179939547=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48337 10627216 100185601879040=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48337 10627216 12752134329713=false := by decide +kernel
theorem low48337 : SquareGoal 48337:=by
  apply via_roots (ps:=mods) (T:=10627216) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
