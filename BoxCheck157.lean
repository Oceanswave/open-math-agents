import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf628 : Cert ws 64 (⟨⟨-268435456,0,268435456,0⟩,⟨-134217728,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .d (.node .b (.node .d (.node .a (.node .b .leaf .leaf) (.node .b .leaf (.node .d (.node .a .leaf (.node .b .leaf .leaf)) .leaf))) .leaf) (.node .d (.node .a (.node .b (.node .d .leaf .leaf) (.node .d .leaf (.node .a .leaf .leaf))) (.node .b (.node .d (.node .a .leaf (.node .b .leaf .leaf)) (.node .a .leaf (.node .b .leaf .leaf))) (.node .d (.node .a .leaf .leaf) (.node .a .leaf (.node .b (.node .d .leaf .leaf) .leaf))))) (.node .a (.node .b .leaf .leaf) (.node .b (.node .d .leaf .leaf) (.node .d (.node .a (.node .b .leaf .leaf) (.node .b (.node .d .leaf .leaf) (.node .d .leaf .leaf))) (.node .a .leaf (.node .b .leaf (.node .d .leaf .leaf)))))))) (.node .b .leaf (.node .d (.node .b .leaf (.node .d (.node .a .leaf .leaf) .leaf)) .leaf))))) (by decide +kernel)
theorem leaf629 : Cert ws 64 (⟨⟨-134217728,0,268435456,0⟩,⟨-67108864,134217728,268435456,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .d (.node .b .leaf (.node .d .leaf .leaf)) .leaf))) (by decide +kernel)
theorem leaf630 : Cert ws 64 (⟨⟨-67108864,0,268435456,0⟩,⟨0,67108864,268435456,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf631 : Cert ws 64 (⟨⟨-67108864,67108864,268435456,0⟩,⟨-33554432,134217728,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .d (.node .b .leaf (.node .d (.node .a .leaf .leaf) .leaf)) .leaf))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
