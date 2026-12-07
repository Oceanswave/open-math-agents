import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[69328039445299,25297527509710,54821620667747,39803946287262]
private def r45569 : RootData:=⟨45569,69328039445299⟩
private theorem cv45569 : Covers (45569^3) r45569.rs := r45569.cover (by unfold RootData.ok r45569; norm_num)
private theorem cover : Covers (45569^3) roots:=by
  rw [show roots=r45569.rs by decide +kernel]
  exact cv45569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45569 9727567 69328039445299=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45569 9727567 25297527509710=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45569 9727567 54821620667747=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45569 9727567 39803946287262=false := by decide +kernel
theorem low45569 : SquareGoal 45569:=by
  apply via_roots (ps:=mods) (T:=9727567) (by decide) (by decide) (by decide) cover
  intro t hu
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
end PowerfulEuclid.Cube.Primitive.Masks
