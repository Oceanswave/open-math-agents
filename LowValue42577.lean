import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[9289283834837,67894341319196,56594113111159,20589512042874]
private def r42577 : RootData:=⟨42577,9289283834837⟩
private theorem cv42577 : Covers (42577^3) r42577.rs := r42577.cover (by unfold RootData.ok r42577; norm_num)
private theorem cover : Covers (42577^3) roots:=by
  rw [show roots=r42577.rs by decide +kernel]
  exact cv42577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42577 8785421 9289283834837=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42577 8785421 67894341319196=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42577 8785421 56594113111159=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42577 8785421 20589512042874=false := by decide +kernel
theorem low42577 : SquareGoal 42577:=by
  apply via_roots (ps:=mods) (T:=8785421) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
