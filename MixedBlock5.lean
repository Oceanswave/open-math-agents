import MixedInput
namespace PrimeFourthUniversal.Mixed.Block5
open PrimeFourthCover
def e40 : Item := ⟨40,24,0,8837457,6102217⟩
def e41 : Item := ⟨41,25,0,10198523,7324707⟩
def e91 : Item := ⟨91,10,0,2094317,467602⟩
def e92 : Item := ⟨92,11,0,1796974,505361⟩
def e93 : Item := ⟨93,12,0,1664574,581864⟩
def e94 : Item := ⟨94,13,0,1625470,691954⟩
def e95 : Item := ⟨95,14,0,1737921,835466⟩
def e96 : Item := ⟨96,15,0,2020438,1016154⟩
def cases_ : List Item := [e40,e41,e91,e92,e93,e94,e95,e96]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count40 : missed 40=6102217 := item_sound 10200000 e40 (List.all_eq_true.mp passed e40 (by decide)) Grow.upper24
theorem count41 : missed 41=7324707 := item_sound 10200000 e41 (List.all_eq_true.mp passed e41 (by decide)) Grow.upper25
theorem count91 : missed 91=467602 := item_sound 10200000 e91 (List.all_eq_true.mp passed e91 (by decide)) Grow.upper10
theorem count92 : missed 92=505361 := item_sound 10200000 e92 (List.all_eq_true.mp passed e92 (by decide)) Grow.upper11
theorem count93 : missed 93=581864 := item_sound 10200000 e93 (List.all_eq_true.mp passed e93 (by decide)) Grow.upper12
theorem count94 : missed 94=691954 := item_sound 10200000 e94 (List.all_eq_true.mp passed e94 (by decide)) Grow.upper13
theorem count95 : missed 95=835466 := item_sound 10200000 e95 (List.all_eq_true.mp passed e95 (by decide)) Grow.upper14
theorem count96 : missed 96=1016154 := item_sound 10200000 e96 (List.all_eq_true.mp passed e96 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block5
