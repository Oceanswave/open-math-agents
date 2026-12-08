import WeightedPopulation
import CompactPure
import ExceptionFirstMoments
namespace FourthKernel.Moments
open PrimeFourthWide PrimeFourthCover PrimeFourthUniversal PrimeFourthWindows Finset

theorem word_moment {P:ℕ→Prop} [DecidablePred P] {b l word k:ℕ}
    (size:word < 2^(b-l)) (fit:b-l≤2^k) (cap:b-l<4294967295)
    (same:∀ q < b,P q ↔ l≤q ∧ word.testBit (q-l)=true):
    (∑ q∈(range b).filter (fun q=>¬P q),q)=
      b*(b-1)/2-(l*ones (b-l) word+weightedPopulation k (b-l) word):=by
  classical
  let A:=word.bitIndices.toFinset
  have sets:(range b).filter P=A.image (fun i=>l+i):=by
    ext q
    constructor
    · intro h;obtain ⟨bound,pq⟩:=mem_filter.mp h
      obtain ⟨lo,bit⟩:=(same q (mem_range.mp bound)).mp pq
      exact mem_image.mpr ⟨q-l,List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr bit),by omega⟩
    · intro h;obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      have bit:=Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)
      have small:i < b-l:=by
        by_contra! high
        exact (not_le_of_gt size) ((Nat.pow_le_pow_right (by decide : 0<2) high).trans (Nat.ge_two_pow_of_testBit bit))
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(same _ (by omega)).mpr ⟨by omega,by simpa using bit⟩⟩
  have ct:A.card=ones (b-l) word:=by rw [ones_eq _ _ size cap];exact List.toFinset_card_of_nodup Nat.bitIndices_nodup
  have rep_:(∑ q∈(range b).filter P,q)=l*ones (b-l) word+weightedPopulation k (b-l) word:=by
    rw [sets,sum_image (fun _ _ _ _ eq=>Nat.add_left_cancel eq),sum_add_distrib,sum_const,nsmul_eq_mul,ct,
      weighted_population_eq size fit cap,mul_comm l]
    rfl
  have total:=Finset.sum_filter_add_sum_filter_not (s:=range b) P (fun q:ℕ=>q)
  rw [Finset.sum_range_id,rep_] at total
  omega

open FullCountInput PrimeFourthBand PrimeFourthUniversal.Compact OMA.S_oeis_a121571 FourthKernel.Tail
theorem pure_index_moment {r b k h K E:ℕ} (base:ℕ→ℕ) (at0:base 0=0) (ss:List Shape) (guard:ℕ)
    (aligned:compatible K base 1 inputs ss=true) (safe:validChain [(guard,0)] ss=true)
    (sel:solo r k h (b+h) K base=true) (opt:(k,h)∈options r)
    (covered:k < (terminal [(guard,0)] ss).length ∧ b+h≤base k+h+(slot (terminal [(guard,0)] ss) k).1)
    (small:r < 240) (lim:240*(b+h)+r≤340250525752) (bits:b-base k≤2^E)
    (above:∀ q,b≤q → q≤1417710523 → Reach k q):
    indexMoment r=(b+h)*(b+h-1)/2-((base k+h)*ones (b-base k) (answerWord ss k (b-base k))+
      weightedPopulation E (b-base k) (answerWord ss k (b-base k))):=by
  classical
  have exact_:=exclusive base at0 inputs same ss aligned guard safe sel opt covered.1 covered.2 small lim
  have width:b+h-(base k+h)=b-base k:=by omega
  have sz:answerWord ss k (b+h-(base k+h))<2^(b+h-(base k+h)):=by
    simp only [answerWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have e:=word_moment (k:=E) sz (width ▸ bits) (by omega) exact_
  have sets:exceptionIndices r=(range (b+h)).filter (fun q=>¬Rep (240*q+r)):=by
    ext q
    simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq,mem_filter,mem_range]
    constructor
    · intro bad;refine ⟨?_,bad⟩
      by_contra! out
      by_cases max_:240*q+r≤340250525752
      · exact bad (from_reach small max_ opt (by omega) (above (q-h) (by omega) (by omega)))
      · exact bad (NoePrior.upper _ (by omega))
    · exact And.right
  rw [indexMoment,sets]
  simpa only [width] using e

#print axioms word_moment
#print axioms pure_index_moment
end FourthKernel.Moments

