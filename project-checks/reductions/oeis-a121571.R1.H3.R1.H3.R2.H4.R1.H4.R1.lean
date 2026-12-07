import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1

/-! Twelve-slab intervals for residue 88. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1
def H1 : Prop := ∀ q : ℕ,1196306294≤q → q≤1256306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H2 : Prop := ∀ q : ℕ,1256306294≤q → q≤1316306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H3 : Prop := ∀ q : ℕ,1316306294≤q → q≤1376306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H4 : Prop := ∀ q : ℕ,1376306294≤q → q≤1417710523 → OMA.S_oeis_a121571.Rep (240*q+88)
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1.H4 := by
  intro a b c d q lo hi
  by_cases z108 : q≤1256306293
  · exact a q (by omega) z108
  by_cases z120 : q≤1316306293
  · exact b q (by omega) z120
  by_cases z132 : q≤1376306293
  · exact c q (by omega) z132
  exact d q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H4_R1
