import Residue87Reduction
import ChoppedCase86
import PairWitness
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

open scoped Classical in
theorem FourthKernel.other87 : OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1.H1 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change f 86=1076230561 ∧ f 231=1076230563 ∧ f 232=f 87+2
  have m86:=PrimeFourthUniversal.Cross.Split86.count86
  exact ⟨(eq 86).trans m86,(eq 231).trans (PrimeFourthUniversal.pair86.trans (congrArg (·+2) m86)),
    (eq 232).trans (PrimeFourthUniversal.pair87.trans (congrArg (·+2) (eq 87).symm))⟩
