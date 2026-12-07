import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[9159071286077,19744280686692,20427734772648,8475617200121]
private def r30689 : RootData:=⟨30689,9159071286077⟩
private theorem cv30689 : Covers (30689^3) r30689.rs := r30689.cover (by unfold RootData.ok r30689; norm_num)
private theorem cover : Covers (30689^3) roots:=by
  rw [show roots=r30689.rs by decide +kernel]
  exact cv30689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30689 5376183 9159071286077=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30689 5376183 19744280686692=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30689 5376183 20427734772648=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30689 5376183 8475617200121=false := by decide +kernel
theorem low30689 : SquareGoal 30689:=by
  apply via_roots (ps:=mods) (T:=5376183) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
