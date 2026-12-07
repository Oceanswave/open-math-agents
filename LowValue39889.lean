import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[4338139913118,38606653640821,57142202291126,49271268415182,24862023511548,59130537239251,14197408737187,6326474861243,47974012862704,18773849438038,37309398088343,29438464212399,44694827714331,15494664289665,34030212939970,26159279064026]
private def r113 : RootData:=⟨113,823562⟩
private theorem cv113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
private def r353 : RootData:=⟨353,12280447⟩
private theorem cv353 : Covers (353^3) r353.rs := r353.cover (by unfold RootData.ok r353; norm_num)
private theorem cover : Covers (39889^3) roots:=by
  rw [show roots=compose (113^3) (353^3) r113.rs r353.rs by decide +kernel,show 39889^3=113^3*353^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv113 cv353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 39889 7966723 4338139913118=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 39889 7966723 38606653640821=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 39889 7966723 57142202291126=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 39889 7966723 49271268415182=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 39889 7966723 24862023511548=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 39889 7966723 59130537239251=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 39889 7966723 14197408737187=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 39889 7966723 6326474861243=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 39889 7966723 47974012862704=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 39889 7966723 18773849438038=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 39889 7966723 37309398088343=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 39889 7966723 29438464212399=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 39889 7966723 44694827714331=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 39889 7966723 15494664289665=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 39889 7966723 34030212939970=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 39889 7966723 26159279064026=false := by decide +kernel
theorem low39889 : SquareGoal 39889:=by
  apply via_roots (ps:=mods) (T:=7966723) (by decide) (by decide) (by decide) cover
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
