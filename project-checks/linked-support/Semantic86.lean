import RepProjection
import FirstSlices
import TopUnion
import FinitePartition
open private PrimeFourthUniversal.Cross.first_bit PrimeFourthUniversal.Cross.end_bit from FirstSlices
open private PrimeFourthUniversal.Cross.Top.sliced_bit from TopUnion
namespace PrimeFourthUniversal.Cross.Residue86
open Finset PrimeFourthBand PrimeFourthWindows PrimeFourthWide PrimeFourthChunks PrimeFourthWindows.SplitCount
open scoped Classical

noncomputable def hits (l n : ℕ) := ((range n).filter (fun i=>OMA.S_oeis_a121571.Rep (240*(l+i)+86))).card

theorem append (l a b : ℕ) : hits l (a+b)=hits l a+hits (l+a) b := by
  unfold hits
  simpa only [Nat.add_assoc] using NoeFiniteCounts.split (fun i=>OMA.S_oeis_a121571.Rep (240*(l+i)+86)) a b

private theorem low_pair {q bound : ℕ} (c : certified 70 bound) (lim : q < bound) (pos : q < Compact.base 70)
    (size : 240*q+86 ≤ 340250525752) :
    OMA.S_oeis_a121571.Rep (240*q+86) ↔ (whole FullCountInput.inputs.reverse 5).testBit q=true := by
  have off:=Cross.read_bit c q lim
  simp only [readWord,Nat.testBit_shiftLeft,decide_eq_false (not_le.mpr pos),Bool.false_and,FullCountInput.same] at off
  rw [Net.Segment.pair_rep (j:=5) (k:=70) (by decide) size (by decide +kernel),←off]
  simp

theorem first_count {s w b : ℕ} (pos : 0 < s) (ww : w ≤ s) (top : s ≤ Compact.base 70)
    (cap : s ≤ b) (max_ : 240*b+86 ≤ 340250525752) (size : s < 4294967295) (c : certified 70 b) :
    hits 0 s=ones s (firstPart 5 s w) := by
  apply Net.Segment.card_model (w:=firstPart 5 s w) (cap_fit _ _) size
  intro i hi
  rw [PrimeFourthUniversal.Cross.first_bit (j:=5) pos ww hi,Nat.zero_add]
  exact (low_pair (q:=i) c (by omega) (by omega) (by omega)).symm

theorem next_count {s w b : ℕ} (pos : 0 < s) (ww : w ≤ s) (top : s+w ≤ Compact.base 70)
    (cap : s+w ≤ b) (max_ : 240*b+86 ≤ 340250525752) (size : w < 4294967295) (c : certified 70 b) :
    hits s w=ones w (ending 5 s w) := by
  apply Net.Segment.card_model (w:=ending 5 s w) (cap_fit _ _) size
  intro i hi
  rw [PrimeFourthUniversal.Cross.end_bit (j:=5) pos ww hi]
  exact (low_pair (q:=s+i) c (by omega) (by omega) (by omega)).symm

theorem tail_count {s w b : ℕ} (sp : 0<s) (half : w ≤ s) (end_ : s+w=b) (base : Compact.base 70=s)
    (size : w<4294967295) (bound : 240*(b-1)+86≤340250525752) (cert : certified 70 b) :
    hits s w=ones w (lastPart 5 70 b s w) := by
  apply Net.Segment.card_model (w:=lastPart 5 70 b s w) (cap_fit _ _) size
  intro i hi
  have off:=Cross.read_bit cert (s+i) (by omega)
  rw [readWord,base,Nat.testBit_shiftLeft] at off
  simp only [decide_eq_true (show s ≤ s+i by omega),Bool.true_and,Nat.add_sub_cancel_left,FullCountInput.same] at off
  have low:=PrimeFourthUniversal.Cross.end_bit (j:=5) sp half hi
  rw [ending,cap_bit,decide_eq_true hi,Bool.and_true] at low
  rw [lastPart,cap_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_or,low,off,Bool.or_eq_true]
  exact (Net.Segment.pair_rep (Q:=s+i) (r:=86) (j:=5) (k:=70) (by decide) (by omega) (by decide +kernel)).symm
end PrimeFourthUniversal.Cross.Residue86
