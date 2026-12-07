import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[5193615372810,90231582451063,77516447210413,17908750613460]
private def r45697 : RootData:=⟨45697,5193615372810⟩
private theorem cv45697 : Covers (45697^3) r45697.rs := r45697.cover (by unfold RootData.ok r45697; norm_num)
private theorem cover : Covers (45697^3) roots:=by
  rw [show roots=r45697.rs by decide +kernel]
  exact cv45697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45697 9768582 5193615372810=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45697 9768582 90231582451063=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45697 9768582 77516447210413=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45697 9768582 17908750613460=false := by decide +kernel
theorem low45697 : SquareGoal 45697:=by
  apply via_roots (ps:=mods) (T:=9768582) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
