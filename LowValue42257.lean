import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[24420575081669,51035808066924,46710562091798,28745821056795]
private def r42257 : RootData:=⟨42257,24420575081669⟩
private theorem cv42257 : Covers (42257^3) r42257.rs := r42257.cover (by unfold RootData.ok r42257; norm_num)
private theorem cover : Covers (42257^3) roots:=by
  rw [show roots=r42257.rs by decide +kernel]
  exact cv42257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 42257 8686563 24420575081669=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 42257 8686563 51035808066924=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 42257 8686563 46710562091798=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 42257 8686563 28745821056795=false := by decide +kernel
theorem low42257 : SquareGoal 42257:=by
  apply via_roots (ps:=mods) (T:=8686563) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
