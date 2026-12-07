import GrowHints
namespace PrimeFourthCover.Mirror
open Finset PrimeFourthRows PrimeFourthBand PrimeFourthWide PrimeFourthChunks
def ps (n : ℕ) := (primeList.take n).reverse
def mark (n k b : ℕ) := (tableWide b k ((ps n).map PrimeFourthCover.W))[k]?.getD 0

theorem complement {n j k total a b : ℕ} (nz : 0 < b) (jfit : j ≤ n)
    (count : (ps n).toFinset.card=n) (nd : (ps n).Nodup) (inside : (ps n).toFinset ⊆ primes.toFinset)
    (weight : ∑ p ∈ (ps n).toFinset,PrimeFourthCover.W p=total) (card : n-j=k)
    (mask : (mark n j b >>> a) &&& ((1 <<< (b-a))-1)=(1 <<< (b-a))-1)
    (q : ℕ) (up : q ≤ total) (lo : a ≤ total-q) (hi : total-q < b) : Reach k q := by
  have bit := congrArg (fun x : ℕ => x.testBit (total-q-a)) mask
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show total-q-a < b-a by omega),Bool.and_true,show a+(total-q-a)=total-q by omega] at bit
  unfold mark at bit
  rw [table_correct _ _ _ nz (le_refl j),segment_bit] at bit
  have wb := (Bool.and_eq_true_iff.mp bit).2
  have raw := rows_whole b (ps n) j (total-q) hi.le
  have ww : PrimeFourthCover.W=(fun p : ℕ => p^4/240) := rfl
  obtain ⟨T,sub,ct,wt⟩ := (row_spec b (ps n) nd j (total-q) hi.le).mp (by rw [raw];simpa only [ww,zero_mul,zero_add] using wb)
  have both := Finset.sum_sdiff sub (f:=PrimeFourthCover.W)
  change ∑ p ∈ T,PrimeFourthCover.W p=total-q at wt
  rw [weight,wt] at both
  exact ⟨(ps n).toFinset \ T,Finset.sdiff_subset.trans inside,by rw [Finset.card_sdiff_of_subset sub,count,ct,card],by omega⟩
end PrimeFourthCover.Mirror

