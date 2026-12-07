import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[81342316527883,78994254652838,87689414421361,72647156759360,12380047351083,10031985476038,18727145244561,3684887582560,44647389749458,42299327874413,50994487642936,35952229980935,49074974129508,46726912254463,55422072022986,40379814360985]
private def r73 : RootData:=⟨73,91625⟩
private theorem cv73 : Covers (73^3) r73.rs := r73.cover (by unfold RootData.ok r73; norm_num)
private def r617 : RootData:=⟨617,192585305⟩
private theorem cv617 : Covers (617^3) r617.rs := r617.cover (by unfold RootData.ok r617; norm_num)
private theorem cover : Covers (45041^3) roots:=by
  rw [show roots=compose (73^3) (617^3) r73.rs r617.rs by decide +kernel,show 45041^3=73^3*617^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv73 cv617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 45041 9558990 81342316527883=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 45041 9558990 78994254652838=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 45041 9558990 87689414421361=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 45041 9558990 72647156759360=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 45041 9558990 12380047351083=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 45041 9558990 10031985476038=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 45041 9558990 18727145244561=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 45041 9558990 3684887582560=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 45041 9558990 44647389749458=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 45041 9558990 42299327874413=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 45041 9558990 50994487642936=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 45041 9558990 35952229980935=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 45041 9558990 49074974129508=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 45041 9558990 46726912254463=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 45041 9558990 55422072022986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 45041 9558990 40379814360985=false := by decide +kernel
theorem low45041 : SquareGoal 45041:=by
  apply via_roots (ps:=mods) (T:=9558990) (by decide) (by decide) (by decide) cover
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
