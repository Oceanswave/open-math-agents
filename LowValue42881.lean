import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[77854643863990,246615316179,48026992776991,30074266403178,78602116767662,994088219851,48774465680663,30821739306850,12775193054950,14015896590980,61796274051792,43843547677979,64832835492861,66073539028891,35005184405862,17052458032049]
private def r137 : RootData:=⟨137,1992655⟩
private theorem cv137 : Covers (137^3) r137.rs := r137.cover (by unfold RootData.ok r137; norm_num)
private def r313 : RootData:=⟨313,17624592⟩
private theorem cv313 : Covers (313^3) r313.rs := r313.cover (by unfold RootData.ok r313; norm_num)
private theorem cover : Covers (42881^3) roots:=by
  rw [show roots=compose (137^3) (313^3) r137.rs r313.rs by decide +kernel,show 42881^3=137^3*313^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv137 cv313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42881 8879680 77854643863990=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42881 8879680 246615316179=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42881 8879680 48026992776991=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42881 8879680 30074266403178=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 42881 8879680 78602116767662=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 42881 8879680 994088219851=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 42881 8879680 48774465680663=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 42881 8879680 30821739306850=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 42881 8879680 12775193054950=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 42881 8879680 14015896590980=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 42881 8879680 61796274051792=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 42881 8879680 43843547677979=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 42881 8879680 64832835492861=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 42881 8879680 66073539028891=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 42881 8879680 35005184405862=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 42881 8879680 17052458032049=false := by decide +kernel
theorem low42881 : SquareGoal 42881:=by
  apply via_roots (ps:=mods) (T:=8879680) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
end PowerfulEuclid.Cube.Primitive.Masks
