import ShiftedRunBoundaries
import CertifiedIndexMoment
namespace FourthKernel.RunStatistics
open FourthKernel.Tail FourthKernel.Moments FourthKernel.ResidueCensus PrimeFourthUniversal
open PrimeFourthCover PrimeFourthBand PrimeFourthWindows PrimeFourthWide FullCountInput Finset OMA.S_oeis_a121571

def Band (r lo hi word:ℕ):Prop:=
    (∀ j<hi,Rep (240*j+r) ↔ lo≤j ∧ word.testBit (j-lo)=true) ∧
      ∀ j,hi≤j → Rep (240*j+r)

theorem pure_band {r b k h K:ℕ} (base:ℕ→ℕ) (at0:base 0=0) (ss:List Shape) (guard:ℕ)
    (aligned:compatible K base 1 inputs ss=true) (safe:validChain [(guard,0)] ss=true)
    (sel:solo r k h (b+h) K base=true) (opt:(k,h)∈options r)
    (covered:k < (terminal [(guard,0)] ss).length ∧ b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small:r<240) (lim:240*(b+h)+r≤340250525752)
    (above:∀ q,b≤q → q≤1417710523 → Reach k q):
    Band r (base k+h) (b+h) (answerWord ss k (b-base k)):=by
  constructor
  · have same_:=exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim
    simpa only [show b+h-(base k+h)=b-base k by omega] using same_
  · intro q outside
    by_cases mx:240*q+r≤340250525752
    · exact from_reach small mx opt (by omega) (above (q-h) (by omega) (by omega))
    · exact NoePrior.upper _ (by omega)

def gainedWord (w prev offset len:ℕ):ℕ:=(newStarts w (prev >>> offset))%2^len

theorem gain_bit {w p off len j:ℕ}:(gainedWord w p off len).testBit j=true ↔
    j<len ∧ w.testBit j=true ∧ p.testBit (off+j)=false:=by
  rw [gainedWord,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,new_starts_bit,Nat.testBit_shiftRight]

theorem comparing_bands {r l u a b w p:ℕ} (order:a≤l) (ends:b≤u)
    (current:Band (r+1) l u w) (prev:Band r a b p):
    exceptionIndices r \ exceptionIndices (r+1)=(bits (gainedWord w p (l-a) (b-l))).image (l+·):=by
  classical
  ext j
  simp only [mem_sdiff,mem_exception_indices,not_not,mem_image,mem_bits,gain_bit]
  constructor
  · rintro ⟨bad,ok⟩
    have hi:j<b:=by by_contra! ge;exact bad (prev.2 _ ge)
    obtain ⟨low,hit⟩:=(current.1 _ (hi.trans_le ends)).mp ok
    refine ⟨j-l,⟨by omega,hit,?_⟩,by omega⟩
    apply Bool.eq_false_iff.mpr
    intro hit'
    exact bad ((prev.1 _ hi).mpr ⟨by omega,by simpa only [show l-a+(j-l)=j-a by omega] using hit'⟩)
  · rintro ⟨v,⟨fit,h,hp⟩,rfl⟩
    have hi:l+v<b:=by omega
    refine ⟨?_,(current.1 _ (hi.trans_le ends)).mpr ⟨by omega,by simpa using h⟩⟩
    intro seen
    have test:=((prev.1 _ hi).mp seen).2
    rw [show l+v-a=l-a+v by omega,hp] at test
    contradiction

theorem adjacent_band_count {r l u a b w p:ℕ} (small:r+1<240) (order:a≤l) (ends:b≤u)
    (cap:b-l<4294967295) (current:Band (r+1) l u w) (prev:Band r a b p):
    (classStarts (r+1)).card+totals[r]! =
      ones (b-l) (gainedWord w p (l-a) (b-l))+totals[r+1]!:=by
  have sz:gainedWord w p (l-a) (b-l)<2^(b-l):=Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [starts_balance small,comparing_bands order ends current prev,card_image_of_injOn (fun a _ b _ eq=>by omega),
    card_bits sz cap]

theorem recover_gain {a b c d e n:ℕ} (h:a+b=c+d) (val:c=e) (check:e+d=b+n):a=n:=by omega

#print axioms pure_band
#print axioms comparing_bands
#print axioms adjacent_band_count
end FourthKernel.RunStatistics

