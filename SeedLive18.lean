import UniqueLiveJump
namespace MinkowskiSeparation.CenterGrowth
open MinkowskiSeparation.Jump
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def initialCell18 : Box:=⟨0x32d,0x78e,0x452,0xa47,0x1ae76,0x40000⟩
theorem locked18 : Locked initialCell18:=by
  have eq:initialCell18=mesh 18 110198:=by decide +kernel
  refine ⟨18,rfl,?_,?_⟩
  · exact eq
  · intro i hi live
    change i=110198
    obtain ⟨ll,rr⟩:=live.1
    change 27549*262144≤65536*(i+1) at ll
    change 65536*i≤27550*262144 at rr
    rcases (show i=110195 ∨ i=110196 ∨ i=110197 ∨ i=110198 ∨ i=110199 ∨ i=110200 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬Live (mesh 18 110195)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110196)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110197)) live).elim
    · rfl
    · exact ((by decide +kernel : ¬Live (mesh 18 110199)) live).elim
    · exact ((by decide +kernel : ¬Live (mesh 18 110200)) live).elim
end MinkowskiSeparation.CenterGrowth
