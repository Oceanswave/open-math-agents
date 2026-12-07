import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[3721988685724,15794088353434,100224658666143,36314869357512,101229362631063,113301462298773,80708581626985,16798792318354,31941685953064,44013785620774,11420904948986,64534566624852,73009665363723,85081765031433,52488884359645,105602546035511]
private def r41 : RootData:=⟨41,22629⟩
private theorem cv41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r1193 : RootData:=⟨1193,112848780⟩
private theorem cv1193 : Covers (1193^3) r1193.rs := r1193.cover (by unfold RootData.ok r1193; norm_num)
private theorem cover : Covers (48913^3) roots:=by
  rw [show roots=compose (41^3) (1193^3) r41.rs r1193.rs by decide +kernel,show 48913^3=41^3*1193^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv41 cv1193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 48913 10817737 3721988685724=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 48913 10817737 15794088353434=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 48913 10817737 100224658666143=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 48913 10817737 36314869357512=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 48913 10817737 101229362631063=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 48913 10817737 113301462298773=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 48913 10817737 80708581626985=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 48913 10817737 16798792318354=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 48913 10817737 31941685953064=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 48913 10817737 44013785620774=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 48913 10817737 11420904948986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 48913 10817737 64534566624852=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 48913 10817737 73009665363723=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 48913 10817737 85081765031433=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 48913 10817737 52488884359645=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 48913 10817737 105602546035511=false := by decide +kernel
theorem low48913 : SquareGoal 48913:=by
  apply via_roots (ps:=mods) (T:=10817737) (by decide) (by decide) (by decide) cover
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
