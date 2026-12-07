import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[22776219741450,4879721546071,12159839985286,15496101302235]
private def r30241 : RootData:=⟨30241,22776219741450⟩
private theorem cv30241 : Covers (30241^3) r30241.rs := r30241.cover (by unfold RootData.ok r30241; norm_num)
private theorem cover : Covers (30241^3) roots:=by
  rw [show roots=r30241.rs by decide +kernel]
  exact cv30241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30241 5258891 22776219741450=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30241 5258891 4879721546071=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30241 5258891 12159839985286=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30241 5258891 15496101302235=false := by decide +kernel
theorem low30241 : SquareGoal 30241:=by
  apply via_roots (ps:=mods) (T:=5258891) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
