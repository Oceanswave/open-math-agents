import MixedInput
namespace PrimeFourthUniversal.Mixed.Block12
open PrimeFourthCover
def e177 : Item := ⟨177,16,2,2258117,1239748⟩
def e178 : Item := ⟨178,17,2,2625876,1513971⟩
def e179 : Item := ⟨179,18,2,3211149,1851046⟩
def e180 : Item := ⟨180,19,2,3819727,2268895⟩
def e181 : Item := ⟨181,20,2,4550860,2787643⟩
def e182 : Item := ⟨182,21,2,5247412,3414470⟩
def e183 : Item := ⟨183,22,2,6470462,4161826⟩
def e184 : Item := ⟨184,23,2,7595736,5053683⟩
def cases_ : List Item := [e177,e178,e179,e180,e181,e182,e183,e184]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count177 : missed 177=1239748 := item_sound 10200000 e177 (List.all_eq_true.mp passed e177 (by decide)) Grow.upper16
theorem count178 : missed 178=1513971 := item_sound 10200000 e178 (List.all_eq_true.mp passed e178 (by decide)) Grow.upper17
theorem count179 : missed 179=1851046 := item_sound 10200000 e179 (List.all_eq_true.mp passed e179 (by decide)) Grow.upper18
theorem count180 : missed 180=2268895 := item_sound 10200000 e180 (List.all_eq_true.mp passed e180 (by decide)) Grow.upper19
theorem count181 : missed 181=2787643 := item_sound 10200000 e181 (List.all_eq_true.mp passed e181 (by decide)) Grow.upper20
theorem count182 : missed 182=3414470 := item_sound 10200000 e182 (List.all_eq_true.mp passed e182 (by decide)) Grow.upper21
theorem count183 : missed 183=4161826 := item_sound 10200000 e183 (List.all_eq_true.mp passed e183 (by decide)) Grow.upper22
theorem count184 : missed 184=5053683 := item_sound 10200000 e184 (List.all_eq_true.mp passed e184 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block12
