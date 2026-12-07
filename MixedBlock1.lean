import MixedInput
namespace PrimeFourthUniversal.Mixed.Block1
open PrimeFourthCover
def e8 : Item := ⟨8,22,3,6470462,620541⟩
def e9 : Item := ⟨9,23,3,7595736,380525⟩
def e10 : Item := ⟨10,10,0,2094317,336307⟩
def e11 : Item := ⟨11,11,0,1796974,344751⟩
def e12 : Item := ⟨12,12,0,1664574,384056⟩
def e13 : Item := ⟨13,13,0,1625470,449770⟩
def e14 : Item := ⟨14,12,3,1664574,541849⟩
def e15 : Item := ⟨15,13,3,1625470,661688⟩
def cases_ : List Item := [e8,e9,e10,e11,e12,e13,e14,e15]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count8 : missed 8=620541 := item_sound 10200000 e8 (List.all_eq_true.mp passed e8 (by decide)) Grow.upper22
theorem count9 : missed 9=380525 := item_sound 10200000 e9 (List.all_eq_true.mp passed e9 (by decide)) Grow.upper23
theorem count10 : missed 10=336307 := item_sound 10200000 e10 (List.all_eq_true.mp passed e10 (by decide)) Grow.upper10
theorem count11 : missed 11=344751 := item_sound 10200000 e11 (List.all_eq_true.mp passed e11 (by decide)) Grow.upper11
theorem count12 : missed 12=384056 := item_sound 10200000 e12 (List.all_eq_true.mp passed e12 (by decide)) Grow.upper12
theorem count13 : missed 13=449770 := item_sound 10200000 e13 (List.all_eq_true.mp passed e13 (by decide)) Grow.upper13
theorem count14 : missed 14=541849 := item_sound 10200000 e14 (List.all_eq_true.mp passed e14 (by decide)) Grow.upper12
theorem count15 : missed 15=661688 := item_sound 10200000 e15 (List.all_eq_true.mp passed e15 (by decide)) Grow.upper13
end PrimeFourthUniversal.Mixed.Block1
