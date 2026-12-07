import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[49098074332969,50392912461784,28931421939867,70559564854886]
private def r46337 : RootData:=⟨46337,49098074332969⟩
private theorem cv46337 : Covers (46337^3) r46337.rs := r46337.cover (by unfold RootData.ok r46337; norm_num)
private theorem cover : Covers (46337^3) roots:=by
  rw [show roots=r46337.rs by decide +kernel]
  exact cv46337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 46337 9974516 49098074332969=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 46337 9974516 50392912461784=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 46337 9974516 28931421939867=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 46337 9974516 70559564854886=false := by decide +kernel
theorem low46337 : SquareGoal 46337:=by
  apply via_roots (ps:=mods) (T:=9974516) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
