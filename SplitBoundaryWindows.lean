import ReverseOptionMasks
import TopUnion
open private PrimeFourthUniversal.Cross.Top.inject_bit from TopWindow
open private PrimeFourthUniversal.Cross.clip_bit from SlicedPopulation
namespace FourthKernel.RunStatistics
open FourthKernel.Moments PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthUniversal.Mixed PrimeFourthWindows PrimeFourthCover PrimeFourthWide PrimeFourthBand PrimeFourthChunks FullCountInput FourthKernel.Tail FourthKernel.ResidueCensus Finset OMA.S_oeis_a121571

def lowWindow (K j lo w:ℕ):ℕ:=
  if lo=0 then ((table w 0 K inputs.reverse)[j]?.getD (0,0)).1
  else ((table lo w K inputs.reverse)[j]?.getD (0,0)).2
def hiWindow (k lo w:ℕ):ℕ:=
  if lo+w≤Compact.base k then 0
  else Top.inject lo w (Compact.base k) (field (fastRow (Compact.build k (lo+w))) k)
def sideWindow (K j k lo w:ℕ):ℕ:=unionWord (lowWindow K j lo w) (hiWindow k lo w)
def boundaryWindow (K j k J H lo w:ℕ):ℕ:=capWord (newStarts (sideWindow K j k lo w) (sideWindow K J H lo w)) w

private theorem low_window_bit {K j lo w i:ℕ} (jk:j≤K) (chunk:lo=0 ∨ w≤lo) (fit:i<w):
    (lowWindow K j lo w).testBit i=(whole weights j).testBit (lo+i):=by
  rw [FullCountInput.same]
  by_cases z:lo=0
  · subst lo
    simpa only [lowWindow,if_true,zero_add,probe,if_pos fit] using
      (table_bit (s:=w) (w:=0) (K:=K) (k:=j) (i:=i) (by omega) (by omega) (by omega) jk inputs.reverse)
  · have e:=table_bit (s:=lo) (w:=w) (K:=K) (k:=j) (i:=lo+i) (by omega) (by omega) (by omega) jk inputs.reverse
    simpa only [lowWindow,if_neg z,probe,if_neg (by omega : ¬lo+i<lo),Nat.add_sub_cancel_left] using e

private theorem hi_window_bit {k lo w i:ℕ} (c:certified k (lo+w)) (fit:i<w):
    (hiWindow k lo w).testBit i=(whole weights k).testBit (lo+i):=by
  rw [←read_bit c (lo+i) (by omega),readWord,Nat.testBit_shiftLeft]
  by_cases absent:lo+w≤Compact.base k
  · simp [hiWindow,absent,show ¬Compact.base k≤lo+i by omega]
  · simpa only [hiWindow,if_neg absent] using PrimeFourthUniversal.Cross.Top.inject_bit lo w (Compact.base k) (field (fastRow (Compact.build k (lo+w))) k) i fit

private theorem represented_bit {r K j k lo w i:ℕ} (small:r<240) (bound:240*(lo+i)+r≤340250525752)
    (o:options r=[(j,0),(k,0)]) (jk:j≤K) (chunk:lo=0 ∨ w≤lo) (c:certified k (lo+w)) (fit:i<w):
    (sideWindow K j k lo w).testBit i=true ↔ Rep (240*(lo+i)+r):=by
  rw [sideWindow,unionWord_eq,Nat.testBit_or,Bool.or_eq_true,low_window_bit jk chunk fit,hi_window_bit c fit,option_whole small bound,o]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro (h|h)
    · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using h⟩
    · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  · rintro ⟨a,b,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,h⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)

theorem boundary_slice {b r t K j k J H lo w:ℕ} (rf:r<240) (tf:t<240)
    (rc:240*(b-1)+r≤340250525752) (tc:240*(b-1)+t≤340250525752)
    (p:options r=[(j,0),(k,0)]) (q:options t=[(J,0),(H,0)]) (s:j≤K) (v:J≤K)
    (chunk:lo=0 ∨ w≤lo) (end_:lo+w≤b) (ck:certified k (lo+w)) (ch:certified H (lo+w)):
    populationAt (newStarts (missingWord b t) (missingWord b r)) lo w=ones w (boundaryWindow K j k J H lo w):=by
  unfold populationAt
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases fit:i<w
  · apply Bool.eq_iff_iff.mpr
    rw [PrimeFourthUniversal.Cross.clip_bit fit,new_starts_bit,last_partial_missing tf tc (by omega)]
    have R:=represented_bit rf (show 240*(lo+i)+r≤340250525752 by omega) p s chunk ck fit
    have T:=represented_bit tf (show 240*(lo+i)+t≤340250525752 by omega) q v chunk ch fit
    simp only [boundaryWindow,cap_bit,decide_eq_true fit,Bool.and_true,new_starts_bit]
    have m:=last_partial_missing (b:=b) (j:=lo+i) rf rc (by omega)
    cases hr:(missingWord b r).testBit (lo+i) <;> cases ht:(sideWindow K J H lo w).testBit i <;> simp_all
  · simp [clippedAt,boundaryWindow,cap_bit,fit]
#print axioms boundary_slice
end FourthKernel.RunStatistics
