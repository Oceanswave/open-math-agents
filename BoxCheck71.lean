import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf284 : Cert ws 64 (⟨⟨-134217728,268435456,167772160,218103808⟩,⟨-100663296,268435456,201326592,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf285 : Cert ws 64 (⟨⟨-134217728,268435456,201326592,201326592⟩,⟨-100663296,268435456,268435456,234881024⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf286 : Cert ws 64 (⟨⟨-134217728,268435456,134217728,234881024⟩,⟨-100663296,268435456,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf287 : Cert ws 64 (⟨⟨-100663296,268435456,134217728,201326592⟩,⟨-83886080,268435456,167772160,218103808⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d .leaf (.node .c .leaf (.node .a (.node .d (.node .c .leaf (.node .a .leaf .leaf)) (.node .c (.node .a (.node .d .leaf .leaf) .leaf) (.node .a (.node .d (.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf .leaf)) .leaf)) (.node .c (.node .a (.node .d .leaf (.node .c .leaf .leaf)) .leaf) (.node .a (.node .d (.node .c .leaf .leaf) (.node .c .leaf .leaf)) (.node .d .leaf .leaf)))) (.node .d .leaf (.node .c .leaf (.node .a .leaf .leaf)))))) (.node .d .leaf (.node .c .leaf (.node .a .leaf .leaf))))))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
