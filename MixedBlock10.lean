import MixedInput
namespace PrimeFourthUniversal.Mixed.Block10
open PrimeFourthCover
def e161 : Item := ⟨161,16,2,2258117,1239747⟩
def e162 : Item := ⟨162,17,2,2625876,1513943⟩
def e163 : Item := ⟨163,18,2,3211149,1850614⟩
def e164 : Item := ⟨164,19,2,3819727,2264496⟩
def e165 : Item := ⟨165,20,2,4550860,2753512⟩
def e166 : Item := ⟨166,21,2,5247412,3202114⟩
def e167 : Item := ⟨167,22,2,6470462,3139322⟩
def e168 : Item := ⟨168,23,2,7595736,1888052⟩
def cases_ : List Item := [e161,e162,e163,e164,e165,e166,e167,e168]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count161 : missed 161=1239747 := item_sound 10200000 e161 (List.all_eq_true.mp passed e161 (by decide)) Grow.upper16
theorem count162 : missed 162=1513943 := item_sound 10200000 e162 (List.all_eq_true.mp passed e162 (by decide)) Grow.upper17
theorem count163 : missed 163=1850614 := item_sound 10200000 e163 (List.all_eq_true.mp passed e163 (by decide)) Grow.upper18
theorem count164 : missed 164=2264496 := item_sound 10200000 e164 (List.all_eq_true.mp passed e164 (by decide)) Grow.upper19
theorem count165 : missed 165=2753512 := item_sound 10200000 e165 (List.all_eq_true.mp passed e165 (by decide)) Grow.upper20
theorem count166 : missed 166=3202114 := item_sound 10200000 e166 (List.all_eq_true.mp passed e166 (by decide)) Grow.upper21
theorem count167 : missed 167=3139322 := item_sound 10200000 e167 (List.all_eq_true.mp passed e167 (by decide)) Grow.upper22
theorem count168 : missed 168=1888052 := item_sound 10200000 e168 (List.all_eq_true.mp passed e168 (by decide)) Grow.upper23
end PrimeFourthUniversal.Mixed.Block10
