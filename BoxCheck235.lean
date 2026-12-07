import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf940 : Cert ws 64 (⟨⟨-134217728,134217728,268435456,134217728⟩,⟨-67108864,201326592,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf941 : Cert ws 64 (⟨⟨-134217728,201326592,268435456,134217728⟩,⟨-67108864,234881024,268435456,201326592⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d (.node .b .leaf (.node .d .leaf .leaf)) .leaf)) (by decide +kernel)
theorem leaf942 : Cert ws 64 (⟨⟨-134217728,234881024,268435456,134217728⟩,⟨-100663296,268435456,268435456,167772160⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .d (.node .a .leaf (.node .b .leaf (.node .d .leaf .leaf))) .leaf))) (by decide +kernel)
theorem leaf943 : Cert ws 64 (⟨⟨-100663296,234881024,268435456,134217728⟩,⟨-67108864,251658240,268435456,167772160⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d (.node .a (.node .b .leaf .leaf) (.node .b (.node .d (.node .a .leaf (.node .b .leaf .leaf)) .leaf) (.node .d (.node .a (.node .b .leaf (.node .d (.node .a .leaf .leaf) .leaf)) (.node .b (.node .d (.node .a (.node .b .leaf .leaf) .leaf) (.node .a .leaf (.node .b .leaf .leaf))) .leaf)) (.node .a (.node .b .leaf .leaf) (.node .b .leaf (.node .d (.node .a .leaf (.node .b .leaf .leaf)) .leaf)))))) (.node .a .leaf (.node .b .leaf (.node .d (.node .a .leaf (.node .b .leaf (.node .d .leaf .leaf))) .leaf))))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
