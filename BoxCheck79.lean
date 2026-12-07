import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf316 : Cert ws 64 (⟨⟨-100663296,268435456,201326592,234881024⟩,⟨-67108864,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf317 : Cert ws 64 (⟨⟨-67108864,268435456,0,134217728⟩,⟨0,268435456,134217728,201326592⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf318 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,134217728⟩,⟨-33554432,268435456,201326592,167772160⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .c .leaf (.node .a (.node .c (.node .d .leaf (.node .a (.node .c .leaf .leaf) .leaf)) (.node .d (.node .a (.node .c .leaf .leaf) .leaf) (.node .a (.node .c .leaf .leaf) (.node .c .leaf (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf)))))) (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))))) .leaf)) (by decide +kernel)
theorem leaf319 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,134217728⟩,⟨-58720256,268435456,234881024,167772160⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c (.node .d (.node .a (.node .c .leaf .leaf) (.node .c (.node .d .leaf .leaf) (.node .d .leaf .leaf))) (.node .a (.node .c .leaf .leaf) (.node .c (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf)) (.node .d (.node .a .leaf .leaf) .leaf)))) (.node .d (.node .a .leaf (.node .c (.node .d .leaf .leaf) .leaf)) .leaf))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
