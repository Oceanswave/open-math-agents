import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf664 : Cert ws 64 (⟨⟨-16777216,150994944,268435456,0⟩,⟨0,167772160,268435456,33554432⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a (.node .b (.node .a .leaf .leaf) (.node .d (.node .a .leaf (.node .b .leaf (.node .d .leaf .leaf))) (.node .a .leaf .leaf))) (.node .b (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf)) (.node .d .leaf (.node .a .leaf .leaf))))) (by decide +kernel)
theorem leaf665 : Cert ws 64 (⟨⟨-33554432,134217728,268435456,33554432⟩,⟨-16777216,142606336,268435456,50331648⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .d .leaf .leaf))) (by decide +kernel)
theorem leaf666 : Cert ws 64 (⟨⟨-33554432,142606336,268435456,33554432⟩,⟨-25165824,150994944,268435456,50331648⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf667 : Cert ws 64 (⟨⟨-25165824,142606336,268435456,33554432⟩,⟨-16777216,146800640,268435456,41943040⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .d (.node .b (.node .a .leaf (.node .d (.node .b .leaf .leaf) .leaf)) (.node .a (.node .d (.node .b .leaf (.node .a .leaf (.node .d .leaf .leaf))) .leaf) (.node .d (.node .b (.node .a (.node .d .leaf .leaf) .leaf) (.node .a (.node .d .leaf (.node .b .leaf .leaf)) .leaf)) (.node .b .leaf (.node .a .leaf .leaf))))) (.node .b .leaf (.node .a .leaf .leaf))))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
