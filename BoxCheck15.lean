import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf60 : Cert ws 64 (⟨⟨-201326592,268435456,33554432,234881024⟩,⟨-167772160,268435456,67108864,251658240⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf61 : Cert ws 64 (⟨⟨-201326592,268435456,0,251658240⟩,⟨-167772160,268435456,67108864,268435456⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf62 : Cert ws 64 (⟨⟨-167772160,268435456,0,234881024⟩,⟨-159383552,268435456,16777216,239075328⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .c .leaf (.node .a (.node .d .leaf (.node .c .leaf (.node .a (.node .d (.node .c .leaf (.node .a .leaf .leaf)) (.node .c (.node .a .leaf .leaf) (.node .a (.node .d .leaf .leaf) .leaf))) .leaf))) .leaf))) (by decide +kernel)
theorem leaf63 : Cert ws 64 (⟨⟨-167772160,268435456,0,239075328⟩,⟨-159383552,268435456,8388608,243269632⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .d (.node .c .leaf (.node .a (.node .c .leaf .leaf) .leaf)) (.node .c (.node .a (.node .d .leaf .leaf) .leaf) (.node .a (.node .d (.node .c .leaf .leaf) (.node .c .leaf (.node .a .leaf .leaf))) (.node .d .leaf .leaf)))) .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
