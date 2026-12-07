import MixedInput
namespace PrimeFourthUniversal.Mixed.Block7
open PrimeFourthCover
def e105 : Item := ⟨105,24,0,8837457,748064⟩
def e106 : Item := ⟨106,25,0,10198523,495109⟩
def e107 : Item := ⟨107,10,0,2094317,467602⟩
def e108 : Item := ⟨108,11,0,1796974,505361⟩
def e109 : Item := ⟨109,12,0,1664574,581864⟩
def e110 : Item := ⟨110,13,0,1625470,691954⟩
def e111 : Item := ⟨111,14,0,1737921,835466⟩
def e112 : Item := ⟨112,15,0,2020438,1016154⟩
def cases_ : List Item := [e105,e106,e107,e108,e109,e110,e111,e112]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count105 : missed 105=748064 := item_sound 10200000 e105 (List.all_eq_true.mp passed e105 (by decide)) Grow.upper24
theorem count106 : missed 106=495109 := item_sound 10200000 e106 (List.all_eq_true.mp passed e106 (by decide)) Grow.upper25
theorem count107 : missed 107=467602 := item_sound 10200000 e107 (List.all_eq_true.mp passed e107 (by decide)) Grow.upper10
theorem count108 : missed 108=505361 := item_sound 10200000 e108 (List.all_eq_true.mp passed e108 (by decide)) Grow.upper11
theorem count109 : missed 109=581864 := item_sound 10200000 e109 (List.all_eq_true.mp passed e109 (by decide)) Grow.upper12
theorem count110 : missed 110=691954 := item_sound 10200000 e110 (List.all_eq_true.mp passed e110 (by decide)) Grow.upper13
theorem count111 : missed 111=835466 := item_sound 10200000 e111 (List.all_eq_true.mp passed e111 (by decide)) Grow.upper14
theorem count112 : missed 112=1016154 := item_sound 10200000 e112 (List.all_eq_true.mp passed e112 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block7
