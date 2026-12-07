import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf764 : Cert ws 64 (⟨⟨-25165824,169869312,268435456,62914560⟩,⟨-20971520,171966464,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .d (.node .b (.node .a (.node .d .leaf (.node .b .leaf .leaf)) .leaf) .leaf) (.node .b (.node .a (.node .d (.node .b (.node .a (.node .d .leaf .leaf) .leaf) (.node .a .leaf .leaf)) (.node .b .leaf (.node .a .leaf (.node .d .leaf .leaf)))) (.node .d (.node .b (.node .a .leaf .leaf) .leaf) (.node .b (.node .a (.node .d .leaf .leaf) .leaf) (.node .a .leaf .leaf)))) (.node .a (.node .d .leaf (.node .b (.node .a (.node .d .leaf .leaf) .leaf) (.node .a .leaf .leaf))) .leaf))) (.node .d .leaf (.node .b (.node .a .leaf .leaf) .leaf)))) (by decide +kernel)
theorem leaf765 : Cert ws 64 (⟨⟨-25165824,171966464,268435456,58720256⟩,⟨-20971520,176160768,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d .leaf (.node .b (.node .a (.node .d .leaf (.node .b (.node .a .leaf .leaf) .leaf)) .leaf) .leaf))) (by decide +kernel)
theorem leaf766 : Cert ws 64 (⟨⟨-20971520,167772160,268435456,58720256⟩,⟨-16777216,176160768,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b (.node .d .leaf (.node .a (.node .b (.node .d .leaf (.node .b (.node .a (.node .d .leaf (.node .b .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) .leaf)) (by decide +kernel)
theorem leaf767 : Cert ws 64 (⟨⟨-25165824,176160768,268435456,50331648⟩,⟨-16777216,184549376,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf .leaf)) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
