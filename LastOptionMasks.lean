import AdjacentOptionMasks
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput FourthKernel.Tail FourthKernel.ResidueCensus Finset OMA.S_oeis_a121571
theorem last_exception_mask {r b:ℕ} (fit:r<240) (bound:240*(b-1)+r≤340250525752)
    (total:ones b (missingWord b r)=totals[r]!):bits (missingWord b r)=exceptionIndices r:=by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro q mem
    have bit:=mem_bits.mp mem
    have lt:q<b:=by
      by_contra! large
      exact (not_le_of_gt (missing_below b r)) ((Nat.pow_le_pow_right (by decide : 0<2) large).trans (Nat.ge_two_pow_of_testBit bit))
    have link:=low_bits (b:=b) (r:=r) (q:=q) (by omega) lt fit (by omega)
    apply mem_exception_indices.mpr
    intro rep
    rw [missingWord,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true lt,link.mp rep] at bit
    contradiction
  · rw [card_bits (missing_below b r) (by omega),cardinal_for_moment r fit,total]

theorem last_partial_missing {b r j:ℕ} (sz:r<240) (lim:240*(b-1)+r≤340250525752) (small:j<b):
    (missingWord b r).testBit j=true ↔ ¬Rep (240*j+r):=by
  have h:=low_bits (b:=b) (q:=j) (by omega) small sz (by omega)
  rw [missingWord,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true small,h]
  cases (lowWord b r).testBit j <;> decide

theorem last_complete_starts {r b:ℕ} (fit:r+1<240) (lim:240*(b-1)+(r+1)≤340250525752)
    (total:ones b (missingWord b (r+1))=totals[r+1]!):
    (classStarts (r+1)).card=ones b (newStarts (missingWord b (r+1)) (missingWord b r)):=by
  have W:=last_exception_mask fit lim total
  have eq:exceptionIndices (r+1) \ exceptionIndices r=bits (newStarts (missingWord b (r+1)) (missingWord b r)):=by
    ext j
    rw [mem_sdiff,←W,mem_bits,mem_bits,new_starts_bit,mem_exception_indices]
    by_cases h:j<b
    · have v:=last_partial_missing (r:=r) (by omega) (by omega : 240*(b-1)+r≤340250525752) h
      cases z:(missingWord b r).testBit j <;> simp_all
    · have zero: (missingWord b (r+1)).testBit j=false:=Nat.testBit_lt_two_pow
        ((missing_below b (r+1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega : b≤j)))
      simp only [zero,Bool.false_eq_true,false_and]
  rw [starts_as_difference fit,eq,card_bits _ (by omega : b<4294967295)]
  exact Nat.xor_lt_two_pow (missing_below b (r+1)) (lt_of_le_of_lt Nat.and_le_left (missing_below b (r+1)))

theorem last_marked_as_low {r b guard:ℕ} {ss:List Shape} (fit:r<240) (bp:0<b)
    (lim:240*(b-1)+r≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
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

theorem last_counted_option_pair {b r guard:ℕ} {ss:List Shape} (fit:r+1<240) (bp:0<b)
    (lim:240*(b-1)+(r+1)≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
    (safe:validChain [(guard,0)] ss=true) (prev:usable guard b ss (options r)=true)
    (curr:usable guard b ss (options (r+1))=true)
    (total:ones b (optionMissing b ss (options (r+1)))=FourthKernel.ResidueCensus.totals[r+1]!):
    (classStarts (r+1)).card=ones b (newStarts (optionMissing b ss (options (r+1))) (optionMissing b ss (options r))):=by
  have P:missingWord b r=optionMissing b ss (options r):=by
    unfold missingWord optionMissing;rw [last_marked_as_low (by omega) bp (by omega) aligned safe prev]
  have C:missingWord b (r+1)=optionMissing b ss (options (r+1)):=by
    unfold missingWord optionMissing;rw [last_marked_as_low fit bp lim aligned safe curr]
  rw [←C,←P]
  exact last_complete_starts fit lim (C ▸ total)
def wideOptionMissing (b:ℕ) (ss:List Shape) (qs:List (ℕ×ℕ)):ℕ:=(widePow b-1) ^^^ markedOptions b ss qs
theorem wide_missing_eq (b:ℕ) (ss:List Shape) (qs:List (ℕ×ℕ)):wideOptionMissing b ss qs=optionMissing b ss qs:=by
  simp only [wideOptionMissing,widePow_eq,optionMissing]
theorem wide_counted_option_pair {b r guard:ℕ} {ss:List Shape} (fit:r+1<240) (bp:0<b)
    (lim:240*(b-1)+(r+1)≤340250525752) (aligned:compatible 75 Compact.base 1 inputs ss=true)
    (safe:validChain [(guard,0)] ss=true) (prev:usable guard b ss (options r)=true)
    (curr:usable guard b ss (options (r+1))=true)
    (total:ones b (wideOptionMissing b ss (options (r+1)))=FourthKernel.ResidueCensus.totals[r+1]!):
    (classStarts (r+1)).card=ones b (newStarts (wideOptionMissing b ss (options (r+1))) (wideOptionMissing b ss (options r))):=by
  simp only [wide_missing_eq] at total ⊢
  exact last_counted_option_pair fit bp lim aligned safe prev curr total
#print axioms wide_counted_option_pair
#print axioms last_marked_as_low
#print axioms last_counted_option_pair
end FourthKernel.RunStatistics


