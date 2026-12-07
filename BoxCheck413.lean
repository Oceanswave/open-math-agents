import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf1652 : Cert ws 64 (⟨⟨-134217728,134217728,0,268435456⟩,⟨-67108864,201326592,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1653 : Cert ws 64 (⟨⟨-134217728,201326592,0,268435456⟩,⟨-100663296,234881024,134217728,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1654 : Cert ws 64 (⟨⟨-134217728,234881024,0,268435456⟩,⟨-117440512,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .c (.node .b (.node .c (.node .a .leaf (.node .b .leaf .leaf)) .leaf) (.node .c (.node .a (.node .b .leaf .leaf) .leaf) (.node .a .leaf (.node .b .leaf .leaf)))) .leaf))) (by decide +kernel)
theorem leaf1655 : Cert ws 64 (⟨⟨-117440512,234881024,0,268435456⟩,⟨-100663296,251658240,67108864,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c (.node .a .leaf (.node .b .leaf (.node .c (.node .a .leaf (.node .b .leaf (.node .c (.node .a .leaf (.node .b .leaf (.node .c (.node .a .leaf .leaf) .leaf))) .leaf))) .leaf))) .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
