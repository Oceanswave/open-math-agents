import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[63882420341379,72493735019438,113696852742594,22679302618223]
private def r51473 : RootData:=⟨51473,63882420341379⟩
private theorem cv51473 : Covers (51473^3) r51473.rs := r51473.cover (by unfold RootData.ok r51473; norm_num)
private theorem cover : Covers (51473^3) roots:=by
  rw [show roots=r51473.rs by decide +kernel]
  exact cv51473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 51473 11678020 63882420341379=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 51473 11678020 72493735019438=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 51473 11678020 113696852742594=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 51473 11678020 22679302618223=false := by decide +kernel
theorem low51473 : SquareGoal 51473:=by
  apply via_roots (ps:=mods) (T:=11678020) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
