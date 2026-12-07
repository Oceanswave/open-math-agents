import MixedInput
namespace PrimeFourthUniversal.Mixed.Block3
open PrimeFourthCover
def e24 : Item := ⟨24,22,3,6470462,741397⟩
def e25 : Item := ⟨25,23,3,7595736,495106⟩
def e26 : Item := ⟨26,10,0,2094317,467602⟩
def e27 : Item := ⟨27,11,0,1796974,505361⟩
def e28 : Item := ⟨28,12,0,1664574,581864⟩
def e29 : Item := ⟨29,13,0,1625470,691954⟩
def e30 : Item := ⟨30,14,0,1737921,835466⟩
def e31 : Item := ⟨31,15,0,2020438,1016154⟩
def cases_ : List Item := [e24,e25,e26,e27,e28,e29,e30,e31]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count24 : missed 24=741397 := item_sound 10200000 e24 (List.all_eq_true.mp passed e24 (by decide)) Grow.upper22
theorem count25 : missed 25=495106 := item_sound 10200000 e25 (List.all_eq_true.mp passed e25 (by decide)) Grow.upper23
theorem count26 : missed 26=467602 := item_sound 10200000 e26 (List.all_eq_true.mp passed e26 (by decide)) Grow.upper10
theorem count27 : missed 27=505361 := item_sound 10200000 e27 (List.all_eq_true.mp passed e27 (by decide)) Grow.upper11
theorem count28 : missed 28=581864 := item_sound 10200000 e28 (List.all_eq_true.mp passed e28 (by decide)) Grow.upper12
theorem count29 : missed 29=691954 := item_sound 10200000 e29 (List.all_eq_true.mp passed e29 (by decide)) Grow.upper13
theorem count30 : missed 30=835466 := item_sound 10200000 e30 (List.all_eq_true.mp passed e30 (by decide)) Grow.upper14
theorem count31 : missed 31=1016154 := item_sound 10200000 e31 (List.all_eq_true.mp passed e31 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block3
