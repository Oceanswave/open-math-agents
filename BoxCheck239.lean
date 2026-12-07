import EightWindowTable
namespace MinkowskiProjective.Bounds.Eight
set_option maxRecDepth 60000
set_option maxHeartbeats 30000000
theorem leaf956 : Cert ws 64 (⟨⟨-67108864,201326592,268435456,134217728⟩,⟨-50331648,234881024,268435456,167772160⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .b .leaf (.node .d (.node .b (.node .d (.node .a .leaf .leaf) .leaf) (.node .d (.node .a (.node .b .leaf .leaf) (.node .b (.node .d .leaf .leaf) .leaf)) (.node .a .leaf (.node .b .leaf (.node .d (.node .a .leaf .leaf) .leaf))))) (.node .b .leaf (.node .d .leaf .leaf))))) (by decide +kernel)
theorem leaf957 : Cert ws 64 (⟨⟨-50331648,201326592,268435456,134217728⟩,⟨-33554432,209715200,268435456,150994944⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf .leaf)) (by decide +kernel)
theorem leaf958 : Cert ws 64 (⟨⟨-50331648,209715200,268435456,134217728⟩,⟨-41943040,218103808,268435456,150994944⟩⟩ : Region) (List.range 256) := inspect_sound (t:=.leaf) (by decide +kernel)
theorem leaf959 : Cert ws 64 (⟨⟨-41943040,209715200,268435456,134217728⟩,⟨-33554432,213909504,268435456,142606336⟩⟩ : Region) (List.range 256) := inspect_sound (t:=(.node .a .leaf (.node .d (.node .b .leaf (.node .a .leaf (.node .d (.node .b (.node .a .leaf (.node .d .leaf .leaf)) (.node .a .leaf .leaf)) (.node .b .leaf (.node .a .leaf (.node .d .leaf .leaf)))))) (.node .b .leaf .leaf)))) (by decide +kernel)
end MinkowskiProjective.Bounds.Eight
