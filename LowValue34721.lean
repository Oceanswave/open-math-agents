import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[17088978576881,24768848010480,21127232502221,20730594085140]
private def r34721 : RootData:=⟨34721,17088978576881⟩
private theorem cv34721 : Covers (34721^3) r34721.rs := r34721.cover (by unfold RootData.ok r34721; norm_num)
private theorem cover : Covers (34721^3) roots:=by
  rw [show roots=r34721.rs by decide +kernel]
  exact cv34721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 34721 6469762 17088978576881=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 34721 6469762 24768848010480=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 34721 6469762 21127232502221=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 34721 6469762 20730594085140=false := by decide +kernel
theorem low34721 : SquareGoal 34721:=by
  apply via_roots (ps:=mods) (T:=6469762) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
