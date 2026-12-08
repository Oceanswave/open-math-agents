import OneCompleteRunMask
import JointRunSources
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput

def optionShapes (ks:List (ℕ×ℕ)) (b:ℕ):List Shape:=inputs.zipIdx.map fun (d,i)=>
  (List.range (min (i+1) 75+1)).map fun j=>
    ((ks.foldl (fun w e=>max w (Compact.width e.1 (b-e.2) (i+1) j)) 0),
     if j=0 then 0 else d-(inputs[j-1]?.getD 0))

def shiftedOptions (qs:List (ℕ×ℕ)):=qs.map fun (k,h)=>(k,Compact.base k+h)
def markedOptions (b:ℕ) (ss:List Shape) (qs:List (ℕ×ℕ)):ℕ:=
  capWord (unite (fastRow ss) (shiftedOptions qs)) b

def usable (guard b:ℕ) (ss:List Shape) (qs:List (ℕ×ℕ)):Bool:=
  qs.all fun (k,h)=>decide (k≤75 ∧ k<(terminal [(guard,0)] ss).length ∧ b≤Compact.base k+h+(slot (terminal [(guard,0)] ss) k).1)

theorem marked_as_low {r b guard:ℕ} {ss:List Shape} (fit:r<240) (bp:0<b)
    (lim:240*b+r≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
    (safe:validChain [(guard,0)] ss=true) (ready:usable guard b ss (options r)=true):
    lowWord b r=markedOptions b ss (options r):=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small:j<b
  · apply Bool.eq_iff_iff.mpr
    rw [←low_bits bp small fit (by omega),option_whole fit (by omega)]
    simp only [markedOptions,cap_bit,decide_eq_true small,Bool.and_true,combined_bits,shiftedOptions,List.mem_map]
    have convert (k h:ℕ) (mem:(k,h)∈options r):
        ((whole weights k) <<< h).testBit j =
          (field (fastRow ss) k <<< (Compact.base k+h)).testBit j:=by
      obtain ⟨hk,hl,hc⟩:=of_decide_eq_true (List.all_eq_true.mp ready (k,h) mem)
      rw [FullCountInput.same,fastRow_eq]
      exact shifted_bit 75 Compact.base (by decide) inputs ss aligned guard safe hk hl hc small
    constructor
    · rintro ⟨k,h,mem,lo,seen⟩
      have same_:=convert k h mem
      rw [Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,seen,Nat.testBit_shiftLeft] at same_
      obtain ⟨reach,bit⟩:=Bool.and_eq_true_iff.mp same_.symm
      exact ⟨k,Compact.base k+h,⟨(k,h),mem,rfl⟩,of_decide_eq_true reach,bit⟩
    · rintro ⟨k,t,⟨⟨a,h⟩,mem,eq⟩,lo,seen⟩
      rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
      have same_:=convert a h mem
      rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and] at same_
      change (field (fastRow ss) a).testBit (j-(Compact.base a+h))=true at seen
      rw [seen] at same_
      obtain ⟨cut,bit⟩:=Bool.and_eq_true_iff.mp same_
      exact ⟨a,h,mem,of_decide_eq_true cut,bit⟩
  · simp [lowWord,markedOptions,cap_bit,small]

def optionMissing (b:ℕ) (ss:List Shape) (qs:List (ℕ×ℕ)):ℕ:=(2^b-1) ^^^ markedOptions b ss qs
theorem counted_option_pair {b r guard:ℕ} {ss:List Shape} (fit:r+1<240) (bp:0<b)
    (lim:240*b+(r+1)≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
    (safe:validChain [(guard,0)] ss=true) (prev:usable guard b ss (options r)=true)
    (curr:usable guard b ss (options (r+1))=true)
    (total:ones b (optionMissing b ss (options (r+1)))=FourthKernel.ResidueCensus.totals[r+1]!):
    (classStarts (r+1)).card=ones b (newStarts (optionMissing b ss (options (r+1))) (optionMissing b ss (options r))):=by
  have P:missingWord b r=optionMissing b ss (options r):=by
    unfold missingWord optionMissing;rw [marked_as_low (by omega) bp (by omega) aligned safe prev]
  have C:missingWord b (r+1)=optionMissing b ss (options (r+1)):=by
    unfold missingWord optionMissing;rw [marked_as_low fit bp lim aligned safe curr]
  rw [←C,←P]
  exact one_complete_starts fit lim (C ▸ total)
#print axioms marked_as_low
#print axioms counted_option_pair
end FourthKernel.RunStatistics

