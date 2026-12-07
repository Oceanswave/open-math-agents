import MixedInput
namespace PrimeFourthUniversal.Mixed.Block6
open PrimeFourthCover
def e97 : Item := ⟨97,16,0,2258117,1239745⟩
def e98 : Item := ⟨98,17,0,2625876,1513941⟩
def e99 : Item := ⟨99,18,0,3211149,1850612⟩
def e100 : Item := ⟨100,19,0,3819727,2264494⟩
def e101 : Item := ⟨101,20,0,4550860,2753510⟩
def e102 : Item := ⟨102,21,0,5247412,3202112⟩
def e103 : Item := ⟨103,22,0,6470462,3139320⟩
def e104 : Item := ⟨104,23,0,7595736,1888050⟩
def cases_ : List Item := [e97,e98,e99,e100,e101,e102,e103,e104]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count97 : missed 97=1239745 := item_sound 10200000 e97 (List.all_eq_true.mp passed e97 (by decide)) Grow.upper16
theorem count98 : missed 98=1513941 := item_sound 10200000 e98 (List.all_eq_true.mp passed e98 (by decide)) Grow.upper17
theorem count99 : missed 99=1850612 := item_sound 10200000 e99 (List.all_eq_true.mp passed e99 (by decide)) Grow.upper18
theorem count100 : missed 100=2264494 := item_sound 10200000 e100 (List.all_eq_true.mp passed e100 (by decide)) Grow.upper19
theorem count101 : missed 101=2753510 := item_sound 10200000 e101 (List.all_eq_true.mp passed e101 (by decide)) Grow.upper20
theorem count102 : missed 102=3202112 := item_sound 10200000 e102 (List.all_eq_true.mp passed e102 (by decide)) Grow.upper21
theorem count103 : missed 103=3139320 := item_sound 10200000 e103 (List.all_eq_true.mp passed e103 (by decide)) Grow.upper22
theorem count104 : missed 104=1888050 := item_sound 10200000 e104 (List.all_eq_true.mp passed e104 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block6
