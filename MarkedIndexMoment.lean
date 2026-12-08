import CertifiedIndexMoment
import Combined
import TailCount
namespace FourthKernel.Moments
open Finset FourthKernel.Tail OMA.S_oeis_a121571 PrimeFourthWide PrimeFourthCover PrimeFourthWindows FullCountInput

theorem marked_index_moment (K guard b r E:ℕ) (base:ℕ→ℕ) (at0:base 0=0) (ss:List Shape)
    (check:compatible K base 1 inputs ss=true) (valid:validChain [(guard,0)] ss=true)
    (wanted:ready K guard b r base ss=true) (hr:145≤r ∧ r≤152) (lim:240*b+r≤340250525752)
    (xs:List (ℕ×List ℕ)) (upper:chain (r-97) 1417710523 b xs=true) (fit:b≤2^E):
    indexMoment r=b*(b-1)/2-weightedPopulation E b (marked b ss base r):=by
  classical
  have size:marked b ss base r < 2^b:=by
    dsimp only [marked]
    rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have e:=word_moment (P:=fun q=>Rep (240*q+r)) (l:=0) (k:=E) (by simpa using size)
    (by simpa using fit) (by omega) (fun q qr=>by simpa using bit_matches K guard b r base at0 inputs same ss check valid wanted q qr hr (by omega))
  have sets:exceptionIndices r=(range b).filter (fun q=>¬Rep (240*q+r)):=by
    ext q
    simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq,mem_filter,mem_range]
    constructor
    · intro bad;refine ⟨?_,bad⟩
      by_contra! high
      by_cases mx:240*q+r≤340250525752
      · exact bad (rep_of_reach r q hr mx (all_reach xs upper q high (by omega)))
      · exact bad (NoePrior.upper _ (by omega))
    · exact And.right
  rw [indexMoment,sets]
  simpa using e

#print axioms marked_index_moment
end FourthKernel.Moments

