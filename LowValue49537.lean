import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[89803186733672,31756369363481,72681452881003,48878103216150]
private def r49537 : RootData:=⟨49537,89803186733672⟩
private theorem cv49537 : Covers (49537^3) r49537.rs := r49537.cover (by unfold RootData.ok r49537; norm_num)
private theorem cover : Covers (49537^3) roots:=by
  rw [show roots=r49537.rs by decide +kernel]
  exact cv49537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 49537 11025405 89803186733672=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 49537 11025405 31756369363481=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 49537 11025405 72681452881003=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 49537 11025405 48878103216150=false := by decide +kernel
theorem low49537 : SquareGoal 49537:=by
  apply via_roots (ps:=mods) (T:=11025405) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
