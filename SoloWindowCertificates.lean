import WindowMomentCertificate
import PureBridge
open private PrimeFourthUniversal.Cross.normalized_bit from BoundedSlice
open private PrimeFourthUniversal.Cross.clip_bit from SlicedPopulation
namespace FourthKernel.Moments
open PrimeFourthUniversal PrimeFourthUniversal.Cross PrimeFourthWide PrimeFourthWindows PrimeFourthBand FullCountInput
def soloSlice (k B off len:ℕ):ℕ:=capWord (Top.read k off len (Compact.build k B)) len
def SourceWord (ss:List Shape) (k s width:ℕ):Prop:=∀ i<width,
    (field (fastRow ss) k).testBit i=(PrimeFourthChunks.whole weights k).testBit (s+i)

theorem compact_source {k b s width:ℕ} (cb:certified k b) (base:Compact.base k=s) (hi:s+width≤b):
    SourceWord (Compact.build k b) k s width:=by
  intro i small
  simpa using PrimeFourthUniversal.Cross.normalized_bit (q:=s+i) cb base (by omega) (by omega)

theorem given_source {ss:List Shape} {K k width guard:ℕ} {base:ℕ→ℕ} (at0:base 0=0)
    (aligned:compatible K base 1 inputs ss=true) (ok:validChain [(guard,0)] ss=true) (hk:k≤K)
    (present:k<(terminal [(guard,0)] ss).length) (fit:width≤(slot (terminal [(guard,0)] ss) k).1):
    SourceWord ss k (base k) width:=by
  intro i hi
  rw [fastRow_eq,FullCountInput.same]
  exact (final_bit K base at0 inputs ss aligned guard ok hk present (lt_of_lt_of_le hi fit)).symm

theorem solo_slice_eq {ss:List Shape} {k s width B off len:ℕ} (kp:0<k) (source:SourceWord ss k s width)
    (within:off+len≤width) (high:s+off+len≤B) (base:Compact.base k=s) (cb:certified k B):
    clippedAt (answerWord ss k width) off len=soloSlice k B off len:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small:i<len
  · have h1:=source (off+i) (by omega)
    have h2:=PrimeFourthUniversal.Cross.normalized_bit (q:=s+(off+i)) cb base (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h2
    simp only [PrimeFourthUniversal.Cross.clip_bit small,answerWord,soloSlice,cap_bit,Top.read_bit _ _ _ _ kp,
      decide_eq_true small,decide_eq_true (show off+i<width by omega),Bool.true_and,Bool.and_true,h1,h2]
  · simp [clippedAt,soloSlice,cap_bit,small]

theorem recover_answer {ss:List Shape} {k width E v:ℕ} (h:windowMoment E (answerWord ss k width) 0 width=v):
    weightedPopulation E width (answerWord ss k width)=v:=
  (window_start (x:=answerWord ss k width) (by unfold answerWord;exact cap_fit _ _)).symm.trans h
#print axioms given_source
#print axioms solo_slice_eq
end FourthKernel.Moments

