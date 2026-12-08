import CrossExact
import MarkedIndexMoment
namespace FourthKernel.Moments
open Finset PrimeFourthCover PrimeFourthRows PrimeFourthChunks PrimeFourthBand PrimeFourthWide PrimeFourthWindows FullCountInput PrimeFourthUniversal PrimeFourthUniversal.Cross OMA.S_oeis_a121571 FourthKernel.Tail

theorem cross_index_moment {j k r b E : ℕ} (lo : certified j b) (hi : certified k b)
    (o : options r=[(j,0),(k,0)]) (rpos : 0<r) (small : r<240)
    (cap : 240*(b-1)+r≤340250525752) (width : b≤1417710524)
    (tail : ∀ q,b≤q → 240*q+r≤340250525752 → Reach k q)
    (fit:b≤2^E) : indexMoment r=b*(b-1)/2-weightedPopulation E b (both j k b) := by
  classical
  have bits (q : ℕ) (qb : q<b) : OMA.S_oeis_a121571.Rep (240*q+r) ↔ (both j k b).testBit q=true := by
    rw [option_whole small (by omega),o,both,cap_mask,Nat.testBit_and,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true qb,Bool.and_true,Nat.testBit_or,read_bit lo q qb,read_bit hi q qb,Bool.or_eq_true]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
    constructor
    · rintro ⟨i,s,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),_,hit⟩
      · exact Or.inl (by simpa using hit)
      · exact Or.inr (by simpa using hit)
    · rintro (l|h)
      · exact ⟨j,0,Or.inl ⟨rfl,rfl⟩,by omega,by simpa using l⟩
      · exact ⟨k,0,Or.inr ⟨rfl,rfl⟩,by omega,by simpa using h⟩
  have sz : both j k b<2^b := by
    rw [both,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have e:=word_moment (P:=fun q=>Rep (240*q+r)) (l:=0) (k:=E) (by simpa using sz)
    (by simpa using fit) (by omega) (fun q qr=>by simpa using bits q qr)
  have sets:exceptionIndices r=(range b).filter (fun q=>¬Rep (240*q+r)):=by
    ext q
    simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq,mem_filter,mem_range]
    constructor
    · intro bad;refine ⟨?_,bad⟩
      by_contra! high
      by_cases mx:240*q+r≤340250525752
      · exact bad (from_reach (k:=k) (h:=0) small mx (by simp [o]) (by omega) (by simpa using tail q high mx))
      · exact bad (NoePrior.upper _ (by omega))
    · exact And.right
  rw [indexMoment,sets]
  simpa using e

#print axioms cross_index_moment
end FourthKernel.Moments
