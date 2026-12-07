import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[8712823890287,21521455728290,28189374201427,2044905417150]
private def r31153 : RootData:=⟨31153,8712823890287⟩
private theorem cv31153 : Covers (31153^3) r31153.rs := r31153.cover (by unfold RootData.ok r31153; norm_num)
private theorem cover : Covers (31153^3) roots:=by
  rw [show roots=r31153.rs by decide +kernel]
  exact cv31153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31153 5498570 8712823890287=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31153 5498570 21521455728290=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31153 5498570 28189374201427=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31153 5498570 2044905417150=false := by decide +kernel
theorem low31153 : SquareGoal 31153:=by
  apply via_roots (ps:=mods) (T:=5498570) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
