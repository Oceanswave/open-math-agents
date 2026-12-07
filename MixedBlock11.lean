import MixedInput
namespace PrimeFourthUniversal.Mixed.Block11
open PrimeFourthCover
def e169 : Item := ⟨169,24,2,8837457,748066⟩
def e170 : Item := ⟨170,25,2,10198523,495111⟩
def e171 : Item := ⟨171,10,2,2094317,467604⟩
def e172 : Item := ⟨172,11,2,1796974,505363⟩
def e173 : Item := ⟨173,12,2,1664574,581866⟩
def e174 : Item := ⟨174,13,2,1625470,691956⟩
def e175 : Item := ⟨175,14,2,1737921,835468⟩
def e176 : Item := ⟨176,15,2,2020438,1016156⟩
def cases_ : List Item := [e169,e170,e171,e172,e173,e174,e175,e176]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count169 : missed 169=748066 := item_sound 10200000 e169 (List.all_eq_true.mp passed e169 (by decide)) Grow.upper24
theorem count170 : missed 170=495111 := item_sound 10200000 e170 (List.all_eq_true.mp passed e170 (by decide)) Grow.upper25
theorem count171 : missed 171=467604 := item_sound 10200000 e171 (List.all_eq_true.mp passed e171 (by decide)) Grow.upper10
theorem count172 : missed 172=505363 := item_sound 10200000 e172 (List.all_eq_true.mp passed e172 (by decide)) Grow.upper11
theorem count173 : missed 173=581866 := item_sound 10200000 e173 (List.all_eq_true.mp passed e173 (by decide)) Grow.upper12
theorem count174 : missed 174=691956 := item_sound 10200000 e174 (List.all_eq_true.mp passed e174 (by decide)) Grow.upper13
theorem count175 : missed 175=835468 := item_sound 10200000 e175 (List.all_eq_true.mp passed e175 (by decide)) Grow.upper14
theorem count176 : missed 176=1016156 := item_sound 10200000 e176 (List.all_eq_true.mp passed e176 (by decide)) Grow.upper15
end PrimeFourthUniversal.Mixed.Block11
