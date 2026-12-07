import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1095180208101,93430748119276,362642128811,94163286198566]
private def r45553 : RootData:=⟨45553,1095180208101⟩
private theorem cv45553 : Covers (45553^3) r45553.rs := r45553.cover (by unfold RootData.ok r45553; norm_num)
private theorem cover : Covers (45553^3) roots:=by
  rw [show roots=r45553.rs by decide +kernel]
  exact cv45553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45553 9722444 1095180208101=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45553 9722444 93430748119276=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45553 9722444 362642128811=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45553 9722444 94163286198566=false := by decide +kernel
theorem low45553 : SquareGoal 45553:=by
  apply via_roots (ps:=mods) (T:=9722444) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
