import MixedInput
namespace PrimeFourthUniversal.Mixed.Block9
open PrimeFourthCover
def e121 : Item := ⟨121,24,0,8837457,6102217⟩
def e122 : Item := ⟨122,25,0,10198523,7324707⟩
def e155 : Item := ⟨155,10,2,2094317,467604⟩
def e156 : Item := ⟨156,11,2,1796974,505363⟩
def e157 : Item := ⟨157,12,2,1664574,581866⟩
def e158 : Item := ⟨158,13,2,1625470,691956⟩
def e159 : Item := ⟨159,14,2,1737921,835468⟩
def e160 : Item := ⟨160,15,2,2020438,1016156⟩
def cases_ : List Item := [e121,e122,e155,e156,e157,e158,e159,e160]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count121 : missed 121=6102217 := item_sound 10200000 e121 (List.all_eq_true.mp passed e121 (by decide)) Grow.upper24
theorem count122 : missed 122=7324707 := item_sound 10200000 e122 (List.all_eq_true.mp passed e122 (by decide)) Grow.upper25
theorem count155 : missed 155=467604 := item_sound 10200000 e155 (List.all_eq_true.mp passed e155 (by decide)) Grow.upper10
theorem count156 : missed 156=505363 := item_sound 10200000 e156 (List.all_eq_true.mp passed e156 (by decide)) Grow.upper11
theorem count157 : missed 157=581866 := item_sound 10200000 e157 (List.all_eq_true.mp passed e157 (by decide)) Grow.upper12
theorem count158 : missed 158=691956 := item_sound 10200000 e158 (List.all_eq_true.mp passed e158 (by decide)) Grow.upper13
theorem count159 : missed 159=835468 := item_sound 10200000 e159 (List.all_eq_true.mp passed e159 (by decide)) Grow.upper14
theorem count160 : missed 160=1016156 := item_sound 10200000 e160 (List.all_eq_true.mp passed e160 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block9
