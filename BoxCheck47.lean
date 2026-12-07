import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf188 : Cert ws 64 (⟨⟨-134217728,268435456,100663296,234881024⟩,⟨-100663296,268435456,134217728,251658240⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .d (.node .c (.node .a (.node .d (.node .c (.node .a (.node .c .leaf .leaf) (.node .d (.node .c .leaf .leaf) .leaf)) (.node .a .leaf .leaf)) .leaf) (.node .d (.node .c (.node .a (.node .d .leaf .leaf) (.node .d (.node .c .leaf .leaf) .leaf)) (.node .a .leaf (.node .d .leaf .leaf))) (.node .c .leaf .leaf))) (.node .a .leaf (.node .c (.node .d (.node .a .leaf .leaf) .leaf) .leaf))) .leaf))) (by decide +kernel)
theorem leaf189 : Cert ws 64 (⟨⟨-134217728,268435456,67108864,251658240⟩,⟨-100663296,268435456,134217728,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c (.node .a .leaf (.node .d (.node .c (.node .a (.node .c .leaf .leaf) (.node .d .leaf .leaf)) .leaf) .leaf)) .leaf)) (by decide +kernel)
theorem leaf190 : Cert ws 64 (⟨⟨-100663296,268435456,0,201326592⟩,⟨-67108864,268435456,67108864,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .c .leaf (.node .a (.node .c .leaf (.node .d .leaf (.node .a .leaf .leaf))) .leaf)) .leaf)) (by decide +kernel)
theorem leaf191 : Cert ws 64 (⟨⟨-100663296,268435456,67108864,201326592⟩,⟨-83886080,268435456,134217728,218103808⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c (.node .a (.node .c (.node .a .leaf .leaf) .leaf) (.node .c .leaf (.node .a (.node .c .leaf .leaf) .leaf))) (.node .a .leaf (.node .c (.node .a .leaf (.node .c (.node .d .leaf .leaf) .leaf)) .leaf)))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
