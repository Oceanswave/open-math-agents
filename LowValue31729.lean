import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24554214534628,7388303898861,6131918261848,25810600171641]
private def r31729 : RootData:=⟨31729,24554214534628⟩
private theorem cv31729 : Covers (31729^3) r31729.rs := r31729.cover (by unfold RootData.ok r31729; norm_num)
private theorem cover : Covers (31729^3) roots:=by
  rw [show roots=r31729.rs by decide +kernel]
  exact cv31729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31729 5651771 24554214534628=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31729 5651771 7388303898861=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31729 5651771 6131918261848=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31729 5651771 25810600171641=false := by decide +kernel
theorem low31729 : SquareGoal 31729:=by
  apply via_roots (ps:=mods) (T:=5651771) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
