import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf1644 : Cert ws 64 (⟨⟨-134217728,0,0,268435456⟩,⟨-67108864,134217728,268435456,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1645 : Cert ws 64 (⟨⟨-67108864,0,0,268435456⟩,⟨0,67108864,134217728,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .a .leaf (.node .c (.node .b .leaf (.node .a .leaf (.node .c (.node .b .leaf (.node .a .leaf .leaf)) .leaf))) .leaf)))) (by decide +kernel)
theorem leaf1646 : Cert ws 64 (⟨⟨-67108864,67108864,0,268435456⟩,⟨-33554432,134217728,134217728,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf1647 : Cert ws 64 (⟨⟨-33554432,67108864,0,268435456⟩,⟨0,100663296,67108864,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .c (.node .b (.node .a (.node .a .leaf (.node .c (.node .b .leaf .leaf) .leaf)) .leaf) (.node .a (.node .c (.node .b (.node .a (.node .a .leaf .leaf) .leaf) (.node .a .leaf .leaf)) (.node .b (.node .a .leaf .leaf) (.node .a .leaf .leaf))) .leaf)) (.node .b (.node .a .leaf .leaf) (.node .a (.node .a .leaf .leaf) .leaf))))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
