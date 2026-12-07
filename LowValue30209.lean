import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[10194706853897,9023942329128,16238982753039,2979666429986,18544298090201,17373533565432,24588573989343,11329257666290,25440566658358,24269802133589,3916602138171,18225526234447,3298438285740,2127673760971,9342714184882,23651638281158]
private def r17 : RootData:=⟨17,4514⟩
private theorem cv17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r1777 : RootData:=⟨1777,4614323569⟩
private theorem cv1777 : Covers (1777^3) r1777.rs := r1777.cover (by unfold RootData.ok r1777; norm_num)
private theorem cover : Covers (30209^3) roots:=by
  rw [show roots=compose (17^3) (1777^3) r17.rs r1777.rs by decide +kernel,show 30209^3=17^3*1777^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv17 cv1777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 30209 5250546 10194706853897=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 30209 5250546 9023942329128=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 30209 5250546 16238982753039=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 30209 5250546 2979666429986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 30209 5250546 18544298090201=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 30209 5250546 17373533565432=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 30209 5250546 24588573989343=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 30209 5250546 11329257666290=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 30209 5250546 25440566658358=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 30209 5250546 24269802133589=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 30209 5250546 3916602138171=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 30209 5250546 18225526234447=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 30209 5250546 3298438285740=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 30209 5250546 2127673760971=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 30209 5250546 9342714184882=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 30209 5250546 23651638281158=false := by decide +kernel
theorem low30209 : SquareGoal 30209:=by
  apply via_roots (ps:=mods) (T:=5250546) (by decide) (by decide) (by decide) cover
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
