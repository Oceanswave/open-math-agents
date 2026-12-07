import MaskBasis11521x0
import MaskBasis11521x1
import MaskBasis11521x2
import MaskBasis11521x3
import MaskBasis11521x4
import MaskBasis11521x5
import MaskBasis11521x6
import MaskBasis11521x7
import MaskBasis11521x8
import MaskBasis11521x9
import MaskBasis11521x10
import MaskBasis11521x11
import MaskBasis11521x12
import MaskBasis11521x13
import MaskBasis11521x14
import MaskBasis11521x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[210432721274,513873689130,763774963319,1489753420846,1015348284631,1318789252487,39468552915,765447010442,1126310677672,1429751645528,150430945956,876409403483,99470328233,402911296089,652812570278,1378791027805]
private def r41 : RootData:=⟨41,22629⟩
private theorem cov41 : Covers (41^3) r41.rs := r41.cover (by unfold RootData.ok r41; norm_num)
private def r281 : RootData:=⟨281,1340430⟩
private theorem cov281 : Covers (281^3) r281.rs := r281.cover (by unfold RootData.ok r281; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (11521^3) rs := by
  rw [show rs=compose (41^3) (281^3) r41.rs r281.rs by decide +kernel,show 11521^3=41^3*281^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov41 cov281
theorem value11521 : SquareGoal 11521 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1236617) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear11521x0
  · exact clear11521x1
  · exact clear11521x2
  · exact clear11521x3
  · exact clear11521x4
  · exact clear11521x5
  · exact clear11521x6
  · exact clear11521x7
  · exact clear11521x8
  · exact clear11521x9
  · exact clear11521x10
  · exact clear11521x11
  · exact clear11521x12
  · exact clear11521x13
  · exact clear11521x14
  · exact clear11521x15
#print axioms value11521
end PowerfulEuclid.Cube.Primitive.Masks
