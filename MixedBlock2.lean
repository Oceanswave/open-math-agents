import MixedInput
namespace PrimeFourthUniversal.Mixed.Block2
open PrimeFourthCover
def e16 : Item := ⟨16,14,3,1737921,811193⟩
def e17 : Item := ⟨17,15,3,2020438,995479⟩
def e18 : Item := ⟨18,16,3,2258117,1220921⟩
def e19 : Item := ⟨19,17,3,2625876,1492927⟩
def e20 : Item := ⟨20,18,3,3211149,1809510⟩
def e21 : Item := ⟨21,19,3,3819727,2117734⟩
def e22 : Item := ⟨22,20,3,4550860,2176898⟩
def e23 : Item := ⟨23,21,3,5247412,1554392⟩
def cases_ : List Item := [e16,e17,e18,e19,e20,e21,e22,e23]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count16 : missed 16=811193 := item_sound 10200000 e16 (List.all_eq_true.mp passed e16 (by decide)) Grow.upper14
theorem count17 : missed 17=995479 := item_sound 10200000 e17 (List.all_eq_true.mp passed e17 (by decide)) Grow.upper15
theorem count18 : missed 18=1220921 := item_sound 10200000 e18 (List.all_eq_true.mp passed e18 (by decide)) Grow.upper16
theorem count19 : missed 19=1492927 := item_sound 10200000 e19 (List.all_eq_true.mp passed e19 (by decide)) Grow.upper17
theorem count20 : missed 20=1809510 := item_sound 10200000 e20 (List.all_eq_true.mp passed e20 (by decide)) Grow.upper18
theorem count21 : missed 21=2117734 := item_sound 10200000 e21 (List.all_eq_true.mp passed e21 (by decide)) Grow.upper19
theorem count22 : missed 22=2176898 := item_sound 10200000 e22 (List.all_eq_true.mp passed e22 (by decide)) Grow.upper20
theorem count23 : missed 23=1554392 := item_sound 10200000 e23 (List.all_eq_true.mp passed e23 (by decide)) Grow.upper21
end PrimeFourthUniversal.Mixed.Block2
