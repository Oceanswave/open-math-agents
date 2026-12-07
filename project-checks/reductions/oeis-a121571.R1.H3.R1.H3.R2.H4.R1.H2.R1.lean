import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1

/-! Twelve-slab intervals for residue 88. Credit: @Oceanswave. -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1
def H1 : Prop := ∀ q : ℕ,716306294≤q → q≤776306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H2 : Prop := ∀ q : ℕ,776306294≤q → q≤836306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H3 : Prop := ∀ q : ℕ,836306294≤q → q≤896306293 → OMA.S_oeis_a121571.Rep (240*q+88)
def H4 : Prop := ∀ q : ℕ,896306294≤q → q≤956306293 → OMA.S_oeis_a121571.Rep (240*q+88)
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1.H2 := by
  intro a b c d q lo hi
  by_cases z12 : q≤776306293
  · exact a q (by omega) z12
  by_cases z24 : q≤836306293
  · exact b q (by omega) z24
  by_cases z36 : q≤896306293
  · exact c q (by omega) z36
  exact d q (by omega) hi
end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H4_R1_H2_R1
