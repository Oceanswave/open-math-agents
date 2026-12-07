import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[67099230809299,24860580577054,30684516170618,61275295215735]
private def r45137 : RootData:=⟨45137,67099230809299⟩
private theorem cv45137 : Covers (45137^3) r45137.rs := r45137.cover (by unfold RootData.ok r45137; norm_num)
private theorem cover : Covers (45137^3) roots:=by
  rw [show roots=r45137.rs by decide +kernel]
  exact cv45137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45137 9589567 67099230809299=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45137 9589567 24860580577054=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45137 9589567 30684516170618=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45137 9589567 61275295215735=false := by decide +kernel
theorem low45137 : SquareGoal 45137:=by
  apply via_roots (ps:=mods) (T:=9589567) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
