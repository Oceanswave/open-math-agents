import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[120602063706379,35614282107414,153648049519317,2568296294476]
private def r53857 : RootData:=⟨53857,120602063706379⟩
private theorem cv53857 : Covers (53857^3) r53857.rs := r53857.cover (by unfold RootData.ok r53857; norm_num)
private theorem cover : Covers (53857^3) roots:=by
  rw [show roots=r53857.rs by decide +kernel]
  exact cv53857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 53857 12498653 120602063706379=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 53857 12498653 35614282107414=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 53857 12498653 153648049519317=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 53857 12498653 2568296294476=false := by decide +kernel
theorem low53857 : SquareGoal 53857:=by
  apply via_roots (ps:=mods) (T:=12498653) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
