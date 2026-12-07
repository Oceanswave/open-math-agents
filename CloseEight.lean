import Full145
import Full146
import Full147
import Full148
import Full149
import Full150
import Full151
import Full152
import OMAReductions.R_oeis_a121571_R1_H3_R1_H4_R2
open PrimeFourthCover
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem piece1 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H1 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H1
  simp only [scalar,missed145,missed146,missed147]
private theorem piece2 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H2 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H2
  simp only [scalar,missed148,missed149,missed150]
private theorem piece3 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H3 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H3
  simp only [scalar,missed151]
private theorem piece4 : OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H4 := by
  unfold OMA.R_oeis_a121571_R1_H3_R1_H4_R2.H4
  simp only [scalar,missed152]
theorem FourthKernel.Eight : OMA.R_oeis_a121571_R1_H3_R1.H4 := OMA.R_oeis_a121571_R1_H3_R1_H4_R2.main piece1 piece2 piece3 piece4
