import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf344 : Cert ws 64 (⟨⟨-33554432,268435456,134217728,134217728⟩,⟨0,268435456,268435456,201326592⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))) .leaf))) .leaf)))) (by decide +kernel)
theorem leaf345 : Cert ws 64 (⟨⟨-67108864,268435456,0,201326592⟩,⟨-33554432,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a .leaf (.node .d .leaf (.node .c .leaf .leaf))))) .leaf))) .leaf))) .leaf))) .leaf))) (by decide +kernel)
theorem leaf346 : Cert ws 64 (⟨⟨-67108864,268435456,0,234881024⟩,⟨-33554432,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .d .leaf (.node .c .leaf (.node .a .leaf .leaf))) .leaf)) (by decide +kernel)
theorem leaf347 : Cert ws 64 (⟨⟨-67108864,268435456,67108864,234881024⟩,⟨-50331648,268435456,100663296,251658240⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
