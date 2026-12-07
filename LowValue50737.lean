import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[80034839597288,14218455037056,82075426378701,12177868255643,116390920628497,50574536068265,118431507409910,48533949286852,49663593305412,114456584410733,51704180086825,112415997629320,16152791254820,80945782360141,18193378036233,78905195578728]
private def r113 : RootData:=⟨113,823562⟩
private theorem cv113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
private def r449 : RootData:=⟨449,64726166⟩
private theorem cv449 : Covers (449^3) r449.rs := r449.cover (by unfold RootData.ok r449; norm_num)
private theorem cover : Covers (50737^3) roots:=by
  rw [show roots=compose (113^3) (449^3) r113.rs r449.rs by decide +kernel,show 50737^3=113^3*449^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv113 cv449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 50737 11428445 80034839597288=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 50737 11428445 14218455037056=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 50737 11428445 82075426378701=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 50737 11428445 12177868255643=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 50737 11428445 116390920628497=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 50737 11428445 50574536068265=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 50737 11428445 118431507409910=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 50737 11428445 48533949286852=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 50737 11428445 49663593305412=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 50737 11428445 114456584410733=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 50737 11428445 51704180086825=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 50737 11428445 112415997629320=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 50737 11428445 16152791254820=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 50737 11428445 80945782360141=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 50737 11428445 18193378036233=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 50737 11428445 78905195578728=false := by decide +kernel
theorem low50737 : SquareGoal 50737:=by
  apply via_roots (ps:=mods) (T:=11428445) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12
  · exact pass13
  · exact pass14
  · exact pass15
end PowerfulEuclid.Cube.Primitive.Masks
