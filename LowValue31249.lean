import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[8362969253754,22151679277495,16083174355785,14431474175464]
private def r31249 : RootData:=⟨31249,8362969253754⟩
private theorem cv31249 : Covers (31249^3) r31249.rs := r31249.cover (by unfold RootData.ok r31249; norm_num)
private theorem cover : Covers (31249^3) roots:=by
  rw [show roots=r31249.rs by decide +kernel]
  exact cv31249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31249 5524006 8362969253754=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31249 5524006 22151679277495=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31249 5524006 16083174355785=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31249 5524006 14431474175464=false := by decide +kernel
theorem low31249 : SquareGoal 31249:=by
  apply via_roots (ps:=mods) (T:=5524006) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
