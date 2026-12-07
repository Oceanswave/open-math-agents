import MixedInput
namespace PrimeFourthUniversal.Mixed.Block8
open PrimeFourthCover
def e113 : Item := ⟨113,16,0,2258117,1239746⟩
def e114 : Item := ⟨114,17,0,2625876,1513969⟩
def e115 : Item := ⟨115,18,0,3211149,1851044⟩
def e116 : Item := ⟨116,19,0,3819727,2268893⟩
def e117 : Item := ⟨117,20,0,4550860,2787641⟩
def e118 : Item := ⟨118,21,0,5247412,3414468⟩
def e119 : Item := ⟨119,22,0,6470462,4161824⟩
def e120 : Item := ⟨120,23,0,7595736,5053681⟩
def cases_ : List Item := [e113,e114,e115,e116,e117,e118,e119,e120]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count113 : missed 113=1239746 := item_sound 10200000 e113 (List.all_eq_true.mp passed e113 (by decide)) Grow.upper16
theorem count114 : missed 114=1513969 := item_sound 10200000 e114 (List.all_eq_true.mp passed e114 (by decide)) Grow.upper17
theorem count115 : missed 115=1851044 := item_sound 10200000 e115 (List.all_eq_true.mp passed e115 (by decide)) Grow.upper18
theorem count116 : missed 116=2268893 := item_sound 10200000 e116 (List.all_eq_true.mp passed e116 (by decide)) Grow.upper19
theorem count117 : missed 117=2787641 := item_sound 10200000 e117 (List.all_eq_true.mp passed e117 (by decide)) Grow.upper20
theorem count118 : missed 118=3414468 := item_sound 10200000 e118 (List.all_eq_true.mp passed e118 (by decide)) Grow.upper21
theorem count119 : missed 119=4161824 := item_sound 10200000 e119 (List.all_eq_true.mp passed e119 (by decide)) Grow.upper22
theorem count120 : missed 120=5053681 := item_sound 10200000 e120 (List.all_eq_true.mp passed e120 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block8
