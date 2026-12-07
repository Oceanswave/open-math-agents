import ChoppedCase86
import ActualPairedThree
import Cross88
import Mirror76
import Mirror77
import MirrorCase84
import MirrorCase85
import MirrorSeed
import NineteenReduction
import PairWitness
import PureCase8
import SplitCase81
import SplitCase82
import SplitCase83
namespace FourthKernel.Paired1
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem sum_values (f : ℕ → ℕ)
    (h81 : f 81=820736525)
    (h82 : f 82=890916797)
    (h83 : f 83=965891219)
    (h226 : f 226=820736527)
    (h227 : f 227=890916799)
    (h228 : f 228=965891221)
    : (([81,82,83,226,227,228] : List ℕ).map f).sum=5355089088 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h81,h82,h83,h226,h227,h228,Nat.reduceAdd]

open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H1 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  have m81 : missed 81=820736525 := PrimeFourthUniversal.Cross.Split81.count81
  have m82 : missed 82=890916797 := PrimeFourthUniversal.Cross.Split82.count82
  have m83 : missed 83=965891219 := PrimeFourthUniversal.Cross.Split83.count83
  have m226 : missed 226=820736527 := by rw [PrimeFourthUniversal.pair81,m81]
  have m227 : missed 227=890916799 := by rw [PrimeFourthUniversal.pair82,m82]
  have m228 : missed 228=965891221 := by rw [PrimeFourthUniversal.pair83,m83]
  change (([81,82,83,226,227,228] : List ℕ).map f).sum=5355089088
  exact sum_values f
    ((eq 81).trans m81)
    ((eq 82).trans m82)
    ((eq 83).trans m83)
    ((eq 226).trans m226)
    ((eq 227).trans m227)
    ((eq 228).trans m228)
end FourthKernel.Paired1
namespace FourthKernel.Paired2
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem sum_values (f : ℕ → ℕ)
    (h84 : f 84=1045638562)
    (h85 : f 85=1123960583)
    (h229 : f 229=1045638564)
    (h230 : f 230=1123960585)
    : (([84,85,229,230] : List ℕ).map f).sum=4339198294 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h84,h85,h229,h230,Nat.reduceAdd]

open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H2 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  have m84 : missed 84=1045638562 := PrimeFourthUniversal.Cross.Mirror84.count84
  have m85 : missed 85=1123960583 := PrimeFourthUniversal.Cross.Mirror85.count85
  have m229 : missed 229=1045638564 := by rw [PrimeFourthUniversal.pair84,m84]
  have m230 : missed 230=1123960585 := by rw [PrimeFourthUniversal.pair85,m85]
  change (([84,85,229,230] : List ℕ).map f).sum=4339198294
  exact sum_values f
    ((eq 84).trans m84)
    ((eq 85).trans m85)
    ((eq 229).trans m229)
    ((eq 230).trans m230)
end FourthKernel.Paired2
theorem FourthKernel.Paired3.piece : OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H3 := FourthKernel.result87
namespace FourthKernel.Paired4

open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

private theorem sum_values (f : ℕ → ℕ)
    (h88 : f 88=3034186)
    (h89 : f 89=749106)
    (h153 : f 153=749108)
    (h233 : f 233=3034188)
    (h234 : f 234=749108)
    : (([88,89,153,233,234] : List ℕ).map f).sum=8315696 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h88,h89,h153,h233,h234,Nat.reduceAdd]

open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H4 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  have m88 : missed 88=3034186 := PrimeFourthUniversal.Compact.Row7.count88
  have m89 : missed 89=749106 := Pure8.count89
  have m153 : missed 153=749108 := Pure8.count153
  have m233 : missed 233=3034188 := by rw [PrimeFourthUniversal.pair88,m88]
  have m234 : missed 234=749108 := Pure8.count234
  change (([88,89,153,233,234] : List ℕ).map f).sum=8315696
  exact sum_values f
    ((eq 88).trans m88)
    ((eq 89).trans m89)
    ((eq 153).trans m153)
    ((eq 233).trans m233)
    ((eq 234).trans m234)
end FourthKernel.Paired4
theorem FourthKernel.Paired : OMA.R_oeis_a121571_R1_H3_R1.H3 := OMA.R_oeis_a121571_R1_H3_R1_H3_R2.main FourthKernel.Paired1.piece FourthKernel.Paired2.piece FourthKernel.Paired3.piece FourthKernel.Paired4.piece
