import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf112 : Cert ws 64 (⟨⟨-50331648,268435456,201326592,67108864⟩,⟨-33554432,268435456,234881024,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf113 : Cert ws 64 (⟨⟨-50331648,268435456,234881024,67108864⟩,⟨-33554432,268435456,268435456,100663296⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf .leaf)) (by decide +kernel)
theorem leaf114 : Cert ws 64 (⟨⟨-50331648,268435456,234881024,100663296⟩,⟨-41943040,268435456,251658240,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf .leaf) .leaf))) .leaf))) .leaf))) (by decide +kernel)
theorem leaf115 : Cert ws 64 (⟨⟨-50331648,268435456,251658240,100663296⟩,⟨-41943040,268435456,268435456,117440512⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .c (.node .d .leaf (.node .a .leaf .leaf)) (.node .d (.node .a (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))) .leaf) (.node .a (.node .c (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf)) (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf))) (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf .leaf) .leaf)))))) .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
