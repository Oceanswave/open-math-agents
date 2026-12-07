import MixedInput
namespace PrimeFourthUniversal.Mixed.Block4
open PrimeFourthCover
def e32 : Item := ⟨32,16,0,2258117,1239746⟩
def e33 : Item := ⟨33,17,0,2625876,1513969⟩
def e34 : Item := ⟨34,18,0,3211149,1851044⟩
def e35 : Item := ⟨35,19,0,3819727,2268893⟩
def e36 : Item := ⟨36,20,0,4550860,2787641⟩
def e37 : Item := ⟨37,21,0,5247412,3414468⟩
def e38 : Item := ⟨38,22,0,6470462,4161824⟩
def e39 : Item := ⟨39,23,0,7595736,5053681⟩
def cases_ : List Item := [e32,e33,e34,e35,e36,e37,e38,e39]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count32 : missed 32=1239746 := item_sound 10200000 e32 (List.all_eq_true.mp passed e32 (by decide)) Grow.upper16
theorem count33 : missed 33=1513969 := item_sound 10200000 e33 (List.all_eq_true.mp passed e33 (by decide)) Grow.upper17
theorem count34 : missed 34=1851044 := item_sound 10200000 e34 (List.all_eq_true.mp passed e34 (by decide)) Grow.upper18
theorem count35 : missed 35=2268893 := item_sound 10200000 e35 (List.all_eq_true.mp passed e35 (by decide)) Grow.upper19
theorem count36 : missed 36=2787641 := item_sound 10200000 e36 (List.all_eq_true.mp passed e36 (by decide)) Grow.upper20
theorem count37 : missed 37=3414468 := item_sound 10200000 e37 (List.all_eq_true.mp passed e37 (by decide)) Grow.upper21
theorem count38 : missed 38=4161824 := item_sound 10200000 e38 (List.all_eq_true.mp passed e38 (by decide)) Grow.upper22
theorem count39 : missed 39=5053681 := item_sound 10200000 e39 (List.all_eq_true.mp passed e39 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block4
