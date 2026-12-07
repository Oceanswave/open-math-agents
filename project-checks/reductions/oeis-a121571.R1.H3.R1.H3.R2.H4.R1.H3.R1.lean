import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1

/-! Twelve-slab intervals for residue 88. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1
def H1 : Prop := ∀ q : ℕ,956306294≤q → q≤1016306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H2 : Prop := ∀ q : ℕ,1016306294≤q → q≤1076306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H3 : Prop := ∀ q : ℕ,1076306294≤q → q≤1136306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H4 : Prop := ∀ q : ℕ,1136306294≤q → q≤1196306293 → OMA.S_oeis_a121571.Rep (240*q+88)
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1.H3 := by
  intro a b c d q lo hi
  by_cases z60 : q≤1016306293
  · exact a q (by omega) z60
  by_cases z72 : q≤1076306293
  · exact b q (by omega) z72
  by_cases z84 : q≤1136306293
  · exact c q (by omega) z84
  exact d q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H3_R1
