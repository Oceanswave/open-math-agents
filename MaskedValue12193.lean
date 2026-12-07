import MaskBasis12193x0
import MaskBasis12193x1
import MaskBasis12193x2
import MaskBasis12193x3
import MaskBasis12193x4
import MaskBasis12193x5
import MaskBasis12193x6
import MaskBasis12193x7
import MaskBasis12193x8
import MaskBasis12193x9
import MaskBasis12193x10
import MaskBasis12193x11
import MaskBasis12193x12
import MaskBasis12193x13
import MaskBasis12193x14
import MaskBasis12193x15
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT
private def rs : List ℕ:=[62033312427,408190010683,1118841060823,1164106415344,1404534142374,1750690840630,648617737713,693883092234,253321404803,599478103059,1310129153199,1355394507720,1213246049998,1559402748254,457329645337,502594999858]
private def r89 : RootData:=⟨89,270241⟩
private theorem cov89 : Covers (89^3) r89.rs := r89.cover (by unfold RootData.ok r89; norm_num)
private def r137 : RootData:=⟨137,1992655⟩
private theorem cov137 : Covers (137^3) r137.rs := r137.cover (by unfold RootData.ok r137; norm_num)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
private theorem cover : Covers (12193^3) rs := by
  rw [show rs=compose (89^3) (137^3) r89.rs r137.rs by decide +kernel,show 12193^3=89^3*137^3 by decide]
  exact compose_cover (by decide) (by decide) (by decide) cov89 cov137
theorem value12193 : SquareGoal 12193 := by
  apply via_roots (ps:=[16,3,5,7,11,13,17,19,23,29,31]) (T:=1346374) (by decide) (by decide) (by decide) cover
  intro t ht
  simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact clear12193x0
  · exact clear12193x1
  · exact clear12193x2
  · exact clear12193x3
  · exact clear12193x4
  · exact clear12193x5
  · exact clear12193x6
  · exact clear12193x7
  · exact clear12193x8
  · exact clear12193x9
  · exact clear12193x10
  · exact clear12193x11
  · exact clear12193x12
  · exact clear12193x13
  · exact clear12193x14
  · exact clear12193x15
#print axioms value12193
end PowerfulEuclid.Cube.Primitive.Masks
