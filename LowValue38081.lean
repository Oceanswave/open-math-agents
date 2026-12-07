import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[33969324086727,35644986344973,11229310653637,3161359292622,19578654140468,21254316398714,52062281192819,43994329831804,237097411635,1912759669881,32720724463986,24652773102971,53310880815560,54986543073806,30570867382470,22502916021455]
private def r113 : RootData:=⟨113,823562⟩
private theorem cv113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
private def r337 : RootData:=⟨337,35979553⟩
private theorem cv337 : Covers (337^3) r337.rs := r337.cover (by unfold RootData.ok r337; norm_num)
private theorem cover : Covers (38081^3) roots:=by
  rw [show roots=compose (113^3) (337^3) r113.rs r337.rs by decide +kernel,show 38081^3=113^3*337^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv113 cv337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 38081 7431261 33969324086727=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 38081 7431261 35644986344973=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 38081 7431261 11229310653637=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 38081 7431261 3161359292622=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 38081 7431261 19578654140468=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 38081 7431261 21254316398714=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 38081 7431261 52062281192819=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 38081 7431261 43994329831804=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 38081 7431261 237097411635=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 38081 7431261 1912759669881=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 38081 7431261 32720724463986=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 38081 7431261 24652773102971=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 38081 7431261 53310880815560=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 38081 7431261 54986543073806=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 38081 7431261 30570867382470=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 38081 7431261 22502916021455=false := by decide +kernel
theorem low38081 : SquareGoal 38081:=by
  apply via_roots (ps:=mods) (T:=7431261) (by decide) (by decide) (by decide) cover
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
