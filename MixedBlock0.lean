import MixedInput
namespace PrimeFourthUniversal.Mixed.Block0
open PrimeFourthCover
def e0 : Item := ⟨0,14,3,1737921,835468⟩
def e1 : Item := ⟨1,15,3,2020438,1016130⟩
def e2 : Item := ⟨2,16,3,2258117,1239377⟩
def e3 : Item := ⟨3,17,3,2625876,1510517⟩
def e4 : Item := ⟨4,18,3,3211149,1826686⟩
def e5 : Item := ⟨5,19,3,3819727,2130445⟩
def e6 : Item := ⟨6,20,3,4550860,2162133⟩
def e7 : Item := ⟨7,21,3,5247412,1463599⟩
def cases_ : List Item := [e0,e1,e2,e3,e4,e5,e6,e7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count0 : missed 0=835468 := item_sound 10200000 e0 (List.all_eq_true.mp passed e0 (by decide)) Grow.upper14
theorem count1 : missed 1=1016130 := item_sound 10200000 e1 (List.all_eq_true.mp passed e1 (by decide)) Grow.upper15
theorem count2 : missed 2=1239377 := item_sound 10200000 e2 (List.all_eq_true.mp passed e2 (by decide)) Grow.upper16
theorem count3 : missed 3=1510517 := item_sound 10200000 e3 (List.all_eq_true.mp passed e3 (by decide)) Grow.upper17
theorem count4 : missed 4=1826686 := item_sound 10200000 e4 (List.all_eq_true.mp passed e4 (by decide)) Grow.upper18
theorem count5 : missed 5=2130445 := item_sound 10200000 e5 (List.all_eq_true.mp passed e5 (by decide)) Grow.upper19
theorem count6 : missed 6=2162133 := item_sound 10200000 e6 (List.all_eq_true.mp passed e6 (by decide)) Grow.upper20
theorem count7 : missed 7=1463599 := item_sound 10200000 e7 (List.all_eq_true.mp passed e7 (by decide)) Grow.upper21
end PrimeFourthUniversal.Mixed.Block0
