import SlicedSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def mods : List ℕ:=[16,3,5,7,11,13,17,19,23,29,31]
private def roots : List ℕ:=[46210862033917,48970373653354,30206452059876,64974783627395,18314682647863,21074194267300,2310272673822,37078604241341,23015490191099,25775001810536,7011080217058,41779411784577,41510054490681,44269566110118,25505644516640,60273976084159]
private def r89 : RootData:=⟨89,270241⟩
private theorem cv89 : Covers (89^3) r89.rs := r89.cover (by unfold RootData.ok r89; norm_num)
private def r457 : RootData:=⟨457,30275086⟩
private theorem cv457 : Covers (457^3) r457.rs := r457.cover (by unfold RootData.ok r457; norm_num)
private theorem cover : Covers (40673^3) roots:=by
  rw [show roots=compose (89^3) (457^3) r89.rs r457.rs by decide +kernel,show 40673^3=89^3*457^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cv89 cv457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass0 : slope mods 40673 8202746 46210862033917=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass1 : slope mods 40673 8202746 48970373653354=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass2 : slope mods 40673 8202746 30206452059876=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass3 : slope mods 40673 8202746 64974783627395=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass4 : slope mods 40673 8202746 18314682647863=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass5 : slope mods 40673 8202746 21074194267300=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass6 : slope mods 40673 8202746 2310272673822=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass7 : slope mods 40673 8202746 37078604241341=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass8 : slope mods 40673 8202746 23015490191099=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass9 : slope mods 40673 8202746 25775001810536=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass10 : slope mods 40673 8202746 7011080217058=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass11 : slope mods 40673 8202746 41779411784577=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass12 : slope mods 40673 8202746 41510054490681=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass13 : slope mods 40673 8202746 44269566110118=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass14 : slope mods 40673 8202746 25505644516640=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pass15 : slope mods 40673 8202746 60273976084159=false := by decide +kernel
theorem low40673 : SquareGoal 40673:=by
  apply via_roots (ps:=mods) (T:=8202746) (by decide) (by decide) (by decide) cover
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
