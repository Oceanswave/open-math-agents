import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf888 : Cert ws 64 (⟨⟨-25165824,201326592,268435456,33554432⟩,⟨-16777216,218103808,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b (.node .d .leaf (.node .a (.node .b (.node .d (.node .a .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) (by decide +kernel)
theorem leaf889 : Cert ws 64 (⟨⟨-33554432,218103808,268435456,0⟩,⟨-16777216,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .d .leaf (.node .a (.node .b (.node .d (.node .a (.node .b (.node .d .leaf (.node .a (.node .b (.node .d .leaf (.node .a .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf) (.node .a (.node .b (.node .d (.node .a (.node .b (.node .d (.node .a .leaf .leaf) .leaf) (.node .d (.node .a .leaf .leaf) (.node .a .leaf .leaf))) .leaf) (.node .a (.node .b .leaf .leaf) (.node .b .leaf .leaf))) (.node .d .leaf (.node .a (.node .b (.node .d (.node .a .leaf .leaf) .leaf) .leaf) .leaf))) .leaf)) .leaf) .leaf))) (by decide +kernel)
theorem leaf890 : Cert ws 64 (⟨⟨-16777216,201326592,268435456,0⟩,⟨0,234881024,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf891 : Cert ws 64 (⟨⟨-33554432,234881024,268435456,0⟩,⟨0,268435456,268435456,67108864⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
