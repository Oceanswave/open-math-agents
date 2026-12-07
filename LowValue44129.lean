import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[53008248592841,32927182165848,59075834292218,26859596466471]
private def r44129 : RootData:=⟨44129,53008248592841⟩
private theorem cv44129 : Covers (44129^3) r44129.rs := r44129.cover (by unfold RootData.ok r44129; norm_num)
private theorem cover : Covers (44129^3) roots:=by
  rw [show roots=r44129.rs by decide +kernel]
  exact cv44129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 44129 9270136 53008248592841=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 44129 9270136 32927182165848=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 44129 9270136 59075834292218=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 44129 9270136 26859596466471=false := by decide +kernel
theorem low44129 : SquareGoal 44129:=by
  apply via_roots (ps:=mods) (T:=9270136) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
