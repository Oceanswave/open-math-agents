import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[36406160494150,94326817813627,120686833358606,10046144949171]
private def r50753 : RootData:=⟨50753,36406160494150⟩
private theorem cv50753 : Covers (50753^3) r50753.rs := r50753.cover (by unfold RootData.ok r50753; norm_num)
private theorem cover : Covers (50753^3) roots:=by
  rw [show roots=r50753.rs by decide +kernel]
  exact cv50753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50753 11433852 36406160494150=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50753 11433852 94326817813627=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50753 11433852 120686833358606=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50753 11433852 10046144949171=false := by decide +kernel
theorem low50753 : SquareGoal 50753:=by
  apply via_roots (ps:=mods) (T:=11433852) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
