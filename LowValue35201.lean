import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[1498930741901,42118994483700,6652063566655,36965861658946]
private def r35201 : RootData:=⟨35201,1498930741901⟩
private theorem cv35201 : Covers (35201^3) r35201.rs := r35201.cover (by unfold RootData.ok r35201; norm_num)
private theorem cover : Covers (35201^3) roots:=by
  rw [show roots=r35201.rs by decide +kernel]
  exact cv35201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 35201 6604386 1498930741901=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 35201 6604386 42118994483700=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 35201 6604386 6652063566655=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 35201 6604386 36965861658946=false := by decide +kernel
theorem low35201 : SquareGoal 35201:=by
  apply via_roots (ps:=mods) (T:=6604386) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
