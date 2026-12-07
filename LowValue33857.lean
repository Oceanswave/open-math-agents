import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[14554818347937,24255340525856,28041844135323,10768314738470]
private def r33857 : RootData:=⟨33857,14554818347937⟩
private theorem cv33857 : Covers (33857^3) r33857.rs := r33857.cover (by unfold RootData.ok r33857; norm_num)
private theorem cover : Covers (33857^3) roots:=by
  rw [show roots=r33857.rs by decide +kernel]
  exact cv33857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 33857 6229780 14554818347937=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 33857 6229780 24255340525856=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 33857 6229780 28041844135323=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 33857 6229780 10768314738470=false := by decide +kernel
theorem low33857 : SquareGoal 33857:=by
  apply via_roots (ps:=mods) (T:=6229780) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
