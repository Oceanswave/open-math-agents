import WideCorrect
import Anchors
namespace PrimeFourthCover.Extra
open PrimeFourthRows PrimeFourthChunks PrimeFourthWide PrimeFourthBand Finset

def seedPrimes : List ℕ := [331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]
def W (p : ℕ) := p^4/240
abbrev seedList := seedPrimes.map W
def seedWord := (tableWide 160000000 9 seedList)[9]?.getD 0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
theorem seed_check :
    (seedWord >>> 82015052) &&& ((1 <<< 77984948)-1)=((1 <<< 77984948)-1) := by decide +kernel

private theorem ones_on {word lo len : ℕ}
    (check : (word >>> lo) &&& ((1 <<< len)-1)=((1 <<< len)-1)) {i : ℕ}
    (l : lo ≤ i) (h : i<lo+len) : word.testBit i=true := by
  have e := congrArg (fun x : ℕ => x.testBit (i-lo)) check
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,show lo+(i-lo)=i by omega,decide_eq_true (show i-lo < len by omega),Bool.and_true] at e
  exact e

theorem seed_reach (q : ℕ) (lo : 82015052≤q) (hi : q≤159999999) :
    ∃ T ⊆ seedPrimes.toFinset, T.card=9 ∧ ∑ p ∈ T, W p=q := by
  have bit := ones_on seed_check lo (by omega)
  have word : seedWord=segment 160000000 (whole seedList 9) 0 :=
    table_correct _ _ _ (by decide) (by decide)
  rw [word,segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole 160000000 seedPrimes 9 q (by omega)
  apply (row_spec 160000000 seedPrimes (by decide +kernel) 9 q (by omega)).mp
  rw [raw]
  have ew : W=(fun p : ℕ => p^4/240) := rfl
  simpa only [seedList,ew,zero_mul,zero_add] using wb

def seedSet := seedPrimes.toFinset

theorem seed_complement (q : ℕ) (lo : 395077637≤q) (hi : q≤473062584) :
    ∃ T ⊆ seedSet, T.card=55 ∧ ∑ p ∈ T, W p=q := by
  have total : ∑ p ∈ seedSet, W p=555077636 := by decide +kernel
  have count : seedSet.card=64 := by decide +kernel
  obtain ⟨s,sub,card,sum⟩ := seed_reach (555077636-q) (by omega) (by omega)
  change s⊆seedSet at sub
  have e := Finset.sum_sdiff sub (f:=W)
  rw [total,sum] at e
  exact ⟨seedSet \ s,Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset sub,count,card],by omega⟩

theorem top152 {q : ℕ} (lo : 395077637≤q) (hi : q≤473062584) : OMA.S_oeis_a121571.Rep (240*q+152) := by
  obtain ⟨t,sub,ct,wt⟩ := seed_complement q lo hi
  have contain : seedSet⊆PrimeFourthRows.primes.toFinset := by rw [primes_explicit];decide +kernel
  apply rep_of_reach 152 q (by decide) (by omega)
  exact ⟨t,sub.trans contain,ct,wt⟩

end PrimeFourthCover.Extra
