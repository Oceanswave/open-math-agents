import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[43456747912763,41084189091606,25806434609186,58734502395183]
private def r43889 : RootData:=⟨43889,43456747912763⟩
private theorem cv43889 : Covers (43889^3) r43889.rs := r43889.cover (by unfold RootData.ok r43889; norm_num)
private theorem cover : Covers (43889^3) roots:=by
  rw [show roots=r43889.rs by decide +kernel]
  exact cv43889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 43889 9194614 43456747912763=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 43889 9194614 41084189091606=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 43889 9194614 25806434609186=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 43889 9194614 58734502395183=false := by decide +kernel
theorem low43889 : SquareGoal 43889:=by
  apply via_roots (ps:=mods) (T:=9194614) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
