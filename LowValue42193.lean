import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[51487079157808,23626977405249,51690262845742,23423793717315]
private def r42193 : RootData:=⟨42193,51487079157808⟩
private theorem cv42193 : Covers (42193^3) r42193.rs := r42193.cover (by unfold RootData.ok r42193; norm_num)
private theorem cover : Covers (42193^3) roots:=by
  rw [show roots=r42193.rs by decide +kernel]
  exact cv42193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42193 8666836 51487079157808=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42193 8666836 23626977405249=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42193 8666836 51690262845742=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42193 8666836 23423793717315=false := by decide +kernel
theorem low42193 : SquareGoal 42193:=by
  apply via_roots (ps:=mods) (T:=8666836) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
