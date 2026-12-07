import MaskBasis10961x0
import MaskBasis10961x1
import MaskBasis10961x2
import MaskBasis10961x3
import MaskBasis10961x4
import MaskBasis10961x5
import MaskBasis10961x6
import MaskBasis10961x7
import MaskBasis10961x8
import MaskBasis10961x9
import MaskBasis10961x10
import MaskBasis10961x11
import MaskBasis10961x12
import MaskBasis10961x13
import MaskBasis10961x14
import MaskBasis10961x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[1047153020475,1000612173513,295403436508,435468623799,316280960168,269740113206,881424509882,1021489697173,346812660688,300271813726,911956210402,1052021397693,1016621319955,970080472993,264871735988,404936923279]
private def r97 : RootData:=⟨97,391944⟩
private theorem cov97 : Covers (97^3) r97.rs := r97.cover (by unfold RootData.ok r97; norm_num)
private def r113 : RootData:=⟨113,823562⟩
private theorem cov113 : Covers (113^3) r113.rs := r113.cover (by unfold RootData.ok r113; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (10961^3) rs := by
  rw [show rs=compose (97^3) (113^3) r97.rs r113.rs by decide +kernel,show 10961^3=97^3*113^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov97 cov113
theorem value10961 : SquareGoal 10961 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1147559) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear10961x0
  · exact clear10961x1
  · exact clear10961x2
  · exact clear10961x3
  · exact clear10961x4
  · exact clear10961x5
  · exact clear10961x6
  · exact clear10961x7
  · exact clear10961x8
  · exact clear10961x9
  · exact clear10961x10
  · exact clear10961x11
  · exact clear10961x12
  · exact clear10961x13
  · exact clear10961x14
  · exact clear10961x15
#print axioms value10961
end PowerfulEuclid.Cube.Primitive.Masks
