import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf1460 : Cert ws 64 (⟨⟨0,150994944,268435456,33554432⟩,⟨16777216,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d .leaf (.node .a (.node .b (.node .d (.node .a .leaf .leaf) (.node .a (.node .b (.node .d (.node .a .leaf .leaf) (.node .b (.node .a (.node .d .leaf .leaf) .leaf) (.node .a .leaf .leaf))) .leaf) .leaf)) .leaf) (.node .b (.node .d .leaf .leaf) .leaf)))) (by decide +kernel)
theorem leaf1461 : Cert ws 64 (⟨⟨16777216,134217728,268435456,33554432⟩,⟨33554432,167772160,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b (.node .d (.node .a (.node .b (.node .d .leaf .leaf) .leaf) .leaf) (.node .a (.node .b (.node .d (.node .a (.node .b (.node .d .leaf (.node .a .leaf .leaf)) .leaf) .leaf) (.node .a (.node .b (.node .d (.node .a .leaf .leaf) (.node .a (.node .b .leaf .leaf) (.node .b (.node .d .leaf .leaf) .leaf))) (.node .d .leaf .leaf)) (.node .b (.node .d (.node .b .leaf .leaf) (.node .a (.node .b .leaf .leaf) .leaf)) .leaf))) (.node .d .leaf (.node .b (.node .a .leaf .leaf) .leaf))) (.node .b (.node .d .leaf (.node .b (.node .a .leaf .leaf) (.node .a .leaf .leaf))) .leaf))) .leaf)) (by decide +kernel)
theorem leaf1462 : Cert ws 64 (⟨⟨0,167772160,268435456,0⟩,⟨33554432,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1463 : Cert ws 64 (⟨⟨33554432,134217728,268435456,0⟩,⟨67108864,201326592,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
