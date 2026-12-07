import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf1540 : Cert ws 64 (⟨⟨33554432,184549376,268435456,100663296⟩,⟨67108864,201326592,268435456,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1541 : Cert ws 64 (⟨⟨0,201326592,268435456,0⟩,⟨67108864,268435456,268435456,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1542 : Cert ws 64 (⟨⟨67108864,134217728,268435456,0⟩,⟨134217728,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1543 : Cert ws 64 (⟨⟨67108864,134217728,268435456,67108864⟩,⟨134217728,167772160,268435456,100663296⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .b (.node .d .leaf (.node .a (.node .b (.node .d .leaf (.node .a (.node .b (.node .d (.node .a (.node .b (.node .d .leaf .leaf) .leaf) (.node .b (.node .d .leaf .leaf) .leaf)) (.node .a (.node .b .leaf .leaf) (.node .b .leaf (.node .d .leaf .leaf)))) (.node .d .leaf (.node .a (.node .b (.node .d .leaf .leaf) .leaf) .leaf))) (.node .b (.node .d .leaf (.node .a (.node .b (.node .d .leaf .leaf) (.node .d .leaf .leaf)) .leaf)) .leaf))) .leaf) .leaf)) .leaf) .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
