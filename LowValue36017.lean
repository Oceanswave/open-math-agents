import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[23391335050211,23330792166702,8480001997107,38242125219806]
private def r36017 : RootData:=⟨36017,23391335050211⟩
private theorem cv36017 : Covers (36017^3) r36017.rs := r36017.cover (by unfold RootData.ok r36017; norm_num)
private theorem cover : Covers (36017^3) roots:=by
  rw [show roots=r36017.rs by decide +kernel]
  exact cv36017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 36017 6835358 23391335050211=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 36017 6835358 23330792166702=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 36017 6835358 8480001997107=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 36017 6835358 38242125219806=false := by decide +kernel
theorem low36017 : SquareGoal 36017:=by
  apply via_roots (ps:=mods) (T:=6835358) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
