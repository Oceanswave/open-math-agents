import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf104 : Cert ws 64 (⟨⟨-67108864,268435456,0,0⟩,⟨0,268435456,134217728,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf105 : Cert ws 64 (⟨⟨-67108864,268435456,134217728,0⟩,⟨-33554432,268435456,201326592,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf .leaf)) (by decide +kernel)
theorem leaf106 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,0⟩,⟨-33554432,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))) .leaf))) .leaf)) (by decide +kernel)
theorem leaf107 : Cert ws 64 (⟨⟨-67108864,268435456,201326592,67108864⟩,⟨-50331648,268435456,234881024,134217728⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d (.node .a (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))) .leaf) (.node .a (.node .c (.node .d .leaf (.node .a .leaf .leaf)) (.node .d (.node .a .leaf (.node .c .leaf .leaf)) (.node .a (.node .c .leaf .leaf) (.node .c .leaf .leaf)))) (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf))) .leaf)))))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
