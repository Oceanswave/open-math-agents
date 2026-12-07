import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[8909860704221,68884469224548,42742991676687,35051338252082]
private def r42689 : RootData:=⟨42689,8909860704221⟩
private theorem cv42689 : Covers (42689^3) r42689.rs := r42689.cover (by unfold RootData.ok r42689; norm_num)
private theorem cover : Covers (42689^3) roots:=by
  rw [show roots=r42689.rs by decide +kernel]
  exact cv42689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42689 8820109 8909860704221=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42689 8820109 68884469224548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42689 8820109 42742991676687=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42689 8820109 35051338252082=false := by decide +kernel
theorem low42689 : SquareGoal 42689:=by
  apply via_roots (ps:=mods) (T:=8820109) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
