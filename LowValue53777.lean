import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[18479330397847,137041910610586,44284098954111,111237142054322]
private def r53777 : RootData:=⟨53777,18479330397847⟩
private theorem cv53777 : Covers (53777^3) r53777.rs := r53777.cover (by unfold RootData.ok r53777; norm_num)
private theorem cover : Covers (53777^3) roots:=by
  rw [show roots=r53777.rs by decide +kernel]
  exact cv53777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53777 12470815 18479330397847=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53777 12470815 137041910610586=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53777 12470815 44284098954111=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53777 12470815 111237142054322=false := by decide +kernel
theorem low53777 : SquareGoal 53777:=by
  apply via_roots (ps:=mods) (T:=12470815) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
