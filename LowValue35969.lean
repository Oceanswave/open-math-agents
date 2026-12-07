import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[11704657681826,34830918076383,45407637368564,1127938389645]
private def r35969 : RootData:=⟨35969,11704657681826⟩
private theorem cv35969 : Covers (35969^3) r35969.rs := r35969.cover (by unfold RootData.ok r35969; norm_num)
private theorem cover : Covers (35969^3) roots:=by
  rw [show roots=r35969.rs by decide +kernel]
  exact cv35969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35969 6821698 11704657681826=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35969 6821698 34830918076383=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35969 6821698 45407637368564=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35969 6821698 1127938389645=false := by decide +kernel
theorem low35969 : SquareGoal 35969:=by
  apply via_roots (ps:=mods) (T:=6821698) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
