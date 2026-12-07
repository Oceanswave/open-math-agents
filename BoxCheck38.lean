import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf152 : Cert ws 64 (⟨⟨-134217728,268435456,117440512,226492416⟩,⟨-117440512,268435456,134217728,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .d (.node .c (.node .a .leaf (.node .d (.node .c (.node .a .leaf (.node .d (.node .c (.node .a .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf) .leaf))) (by decide +kernel)
theorem leaf153 : Cert ws 64 (⟨⟨-117440512,268435456,67108864,201326592⟩,⟨-100663296,268435456,134217728,218103808⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c (.node .a .leaf (.node .c .leaf .leaf)) (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf .leaf)) .leaf))) .leaf))))) (by decide +kernel)
theorem leaf154 : Cert ws 64 (⟨⟨-117440512,268435456,67108864,218103808⟩,⟨-100663296,268435456,100663296,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .d .leaf (.node .c .leaf (.node .d .leaf (.node .c (.node .a (.node .d .leaf (.node .c .leaf .leaf)) .leaf) (.node .a (.node .d (.node .c .leaf .leaf) (.node .c .leaf .leaf)) (.node .d .leaf (.node .c .leaf .leaf))))))) (.node .d .leaf (.node .c .leaf .leaf)))) (by decide +kernel)
theorem leaf155 : Cert ws 64 (⟨⟨-117440512,268435456,100663296,218103808⟩,⟨-100663296,268435456,117440512,226492416⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf .leaf)) .leaf))) .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
