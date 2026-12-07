import MaskBasis10897x0
import MaskBasis10897x1
import MaskBasis10897x2
import MaskBasis10897x3
import MaskBasis10897x4
import MaskBasis10897x5
import MaskBasis10897x6
import MaskBasis10897x7
import MaskBasis10897x8
import MaskBasis10897x9
import MaskBasis10897x10
import MaskBasis10897x11
import MaskBasis10897x12
import MaskBasis10897x13
import MaskBasis10897x14
import MaskBasis10897x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1288577684636,1173185832551,864530852383,303272660531,120774171722,5382319637,990687343742,429429151890,361498666716,246106814631,1231411838736,670153646884,1047853189642,932461337557,623806357389,62548165537]
private def r17 : RootData:=⟨17,4514⟩
private theorem cov17 : Covers (17^3) r17.rs := r17.cover (by unfold RootData.ok r17; norm_num)
private def r641 : RootData:=⟨641,148549504⟩
private theorem cov641 : Covers (641^3) r641.rs := r641.cover (by unfold RootData.ok r641; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10897^3) rs := by
  rw [show rs=compose (17^3) (641^3) r17.rs r641.rs by decide +kernel,show 10897^3=17^3*641^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov17 cov641
theorem value10897 : SquareGoal 10897 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1137523) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear10897x0
  · exact clear10897x1
  · exact clear10897x2
  · exact clear10897x3
  · exact clear10897x4
  · exact clear10897x5
  · exact clear10897x6
  · exact clear10897x7
  · exact clear10897x8
  · exact clear10897x9
  · exact clear10897x10
  · exact clear10897x11
  · exact clear10897x12
  · exact clear10897x13
  · exact clear10897x14
  · exact clear10897x15
#print axioms value10897
end PowerfulEuclid.Cube.Primitive.Masks
