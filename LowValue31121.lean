import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[7576812298987,22564394085574,30126985195285,14221189276]
private def r31121 : RootData:=⟨31121,7576812298987⟩
private theorem cv31121 : Covers (31121^3) r31121.rs := r31121.cover (by unfold RootData.ok r31121; norm_num)
private theorem cover : Covers (31121^3) roots:=by
  rw [show roots=r31121.rs by decide +kernel]
  exact cv31121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 31121 5490100 7576812298987=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 31121 5490100 22564394085574=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 31121 5490100 30126985195285=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 31121 5490100 14221189276=false := by decide +kernel
theorem low31121 : SquareGoal 31121:=by
  apply via_roots (ps:=mods) (T:=5490100) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
