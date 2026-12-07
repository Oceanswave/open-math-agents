import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[54379199439141,148375288177029,28151317833342,11034565898059,15193315707740,109189404445628,152534037986710,135417286051427,161016740298680,91444225151799,134788858692881,117672106757598,72124378732970,2551863586089,45896497127171,28779745191888]
private def r17 : RootData:=⟨17,4514⟩
private theorem cv17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r3217 : RootData:=⟨3217,11698901012⟩
private theorem cv3217 : Covers (3217^3) r3217.rs := r3217.cover (by unfold RootData.ok r3217; norm_num)
private theorem cover : Covers (54689^3) roots:=by
  rw [show roots=compose (17^3) (3217^3) r17.rs r3217.rs by decide +kernel,show 54689^3=17^3*3217^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv17 cv3217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 54689 12789394 54379199439141=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 54689 12789394 148375288177029=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 54689 12789394 28151317833342=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 54689 12789394 11034565898059=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 54689 12789394 15193315707740=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 54689 12789394 109189404445628=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 54689 12789394 152534037986710=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 54689 12789394 135417286051427=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 54689 12789394 161016740298680=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 54689 12789394 91444225151799=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 54689 12789394 134788858692881=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 54689 12789394 117672106757598=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 54689 12789394 72124378732970=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 54689 12789394 2551863586089=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 54689 12789394 45896497127171=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 54689 12789394 28779745191888=false := by decide +kernel
theorem low54689 : SquareGoal 54689:=by
  apply via_roots (ps:=mods) (T:=12789394) (by decide) (by decide) (by decide) cover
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
