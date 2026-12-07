import MixedInput
namespace PrimeFourthUniversal.Mixed.Block13
open PrimeFourthCover
def e185 : Item := ⟨185,24,2,8837457,6102219⟩
def e186 : Item := ⟨186,25,2,10198523,7324709⟩
def e236 : Item := ⟨236,10,2,2094317,467604⟩
def e237 : Item := ⟨237,11,2,1796974,505363⟩
def e238 : Item := ⟨238,12,2,1664574,581866⟩
def e239 : Item := ⟨239,13,2,1625470,691956⟩
def cases_ : List Item := [e185,e186,e236,e237,e238,e239]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 20000000 in
def passed : cases_.all (itemCheck 10200000)=true := by decide +kernel
theorem count185 : missed 185=6102219 := item_sound 10200000 e185 (List.all_eq_true.mp passed e185 (by decide)) Grow.upper24
theorem count186 : missed 186=7324709 := item_sound 10200000 e186 (List.all_eq_true.mp passed e186 (by decide)) Grow.upper25
theorem count236 : missed 236=467604 := item_sound 10200000 e236 (List.all_eq_true.mp passed e236 (by decide)) Grow.upper10
theorem count237 : missed 237=505363 := item_sound 10200000 e237 (List.all_eq_true.mp passed e237 (by decide)) Grow.upper11
theorem count238 : missed 238=581866 := item_sound 10200000 e238 (List.all_eq_true.mp passed e238 (by decide)) Grow.upper12
theorem count239 : missed 239=691956 := item_sound 10200000 e239 (List.all_eq_true.mp passed e239 (by decide)) Grow.upper13
end PrimeFourthUniversal.Mixed.Block13
