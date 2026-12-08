import CertifiedIndexMoment
import MixedInput
namespace FourthKernel.Moments
open Finset FourthKernel.Tail OMA.S_oeis_a121571 PrimeFourthWide PrimeFourthCover PrimeFourthUniversal PrimeFourthUniversal.Mixed
open PrimeFourthRows PrimeFourthBand PrimeFourthWindows PrimeFourthChunks FullCountInput

theorem mixed_index_moment {r b k h start E:ℕ} (pos:0<b) (small:r<240) (lim:240*b+r≤340250525752)
    (opt:(k,h)∈options r) (low:start+h≤b) (fit:b≤2^E)
    (above:∀ q,start≤q → q≤1417710523 → Reach k q):
    indexMoment r=b*(b-1)/2-weightedPopulation E b (lowWord b r):=by
  classical
  have sz:lowWord b r < 2^b:=by
    rw [lowWord,cap_mask,Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have e:=word_moment (P:=fun q=>Rep (240*q+r)) (l:=0) (k:=E) (by simpa using sz)
    (by simpa using fit) (by omega) (fun q qr=>by simpa using low_bits pos qr small (by omega))
  have sets:exceptionIndices r=(range b).filter (fun q=>¬Rep (240*q+r)):=by
    ext q
    simp only [exceptionIndices,Set.Finite.mem_toFinset,exceptions,Set.mem_setOf_eq,mem_filter,mem_range]
    constructor
    · intro bad;refine ⟨?_,bad⟩
      by_contra! high
      by_cases mx:240*q+r≤340250525752
      · exact bad (from_reach small mx opt (by omega) (above (q-h) (by omega) (by omega)))
      · exact bad (NoePrior.upper _ (by omega))
    · exact And.right
  rw [indexMoment,sets]
  simpa using e

#print axioms mixed_index_moment
end FourthKernel.Moments

