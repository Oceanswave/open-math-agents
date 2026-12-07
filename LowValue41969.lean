import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[3697087748105,70226981308104,17821459357621,56102609698588]
private def r41969 : RootData:=⟨41969,3697087748105⟩
private theorem cv41969 : Covers (41969^3) r41969.rs := r41969.cover (by unfold RootData.ok r41969; norm_num)
private theorem cover : Covers (41969^3) roots:=by
  rw [show roots=r41969.rs by decide +kernel]
  exact cv41969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 41969 8597910 3697087748105=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 41969 8597910 70226981308104=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 41969 8597910 17821459357621=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 41969 8597910 56102609698588=false := by decide +kernel
theorem low41969 : SquareGoal 41969:=by
  apply via_roots (ps:=mods) (T:=8597910) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
