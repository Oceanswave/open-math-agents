import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[13356901608016,60821098810897,52257948178160,21920052240753]
private def r42017 : RootData:=⟨42017,13356901608016⟩
private theorem cv42017 : Covers (42017^3) r42017.rs := r42017.cover (by unfold RootData.ok r42017; norm_num)
private theorem cover : Covers (42017^3) roots:=by
  rw [show roots=r42017.rs by decide +kernel]
  exact cv42017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42017 8612665 13356901608016=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42017 8612665 60821098810897=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42017 8612665 52257948178160=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42017 8612665 21920052240753=false := by decide +kernel
theorem low42017 : SquareGoal 42017:=by
  apply via_roots (ps:=mods) (T:=8612665) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
