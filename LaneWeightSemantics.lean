import GroupedLanePasses
import WeightedPopulation
open private PrimeFourthFields.digit_spec from Fields
namespace FourthKernel.Moments
open PrimeFourthFields PrimeFourthWide Finset

theorem eval_binary_weight (g:ℕ→ℕ) (start n x:ℕ):
    linearWeight g start (binaryDigits n x)=∑ i∈range n,if x.testBit i then g (start+i) else 0:=by
  induction n generalizing start x with
  | zero=>simp [linearWeight,binaryDigits]
  | succ n ih=>
    rw [binaryDigits,linearWeight,ih,Finset.sum_range_succ']
    simp only [Nat.testBit_add_one,Nat.testBit_zero,Nat.add_zero]
    have eq (i:ℕ):start+(i+1)=start+1+i:=by omega
    conv_rhs => enter [1,2,i]; rw [eq i]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h,add_comm]

theorem eval_binary_set (g:ℕ→ℕ) (n x:ℕ) (small:x<2^n):
    linearWeight g 0 (binaryDigits n x)=∑ i∈x.bitIndices.toFinset,g i:=by
  classical
  have set_:(range n).filter (fun i=>x.testBit i=true)=x.bitIndices.toFinset:=by
    ext i
    simp only [mem_filter,mem_range,List.mem_toFinset,Nat.mem_bitIndices]
    refine ⟨And.right,fun hi=>⟨?_,hi⟩⟩
    by_contra! large
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0<2) large).trans (Nat.ge_two_pow_of_testBit hi))) small
  rw [eval_binary_weight]
  simpa only [Nat.zero_add,←Finset.sum_filter,set_]

theorem grouped_length_le (d:ℕ) (v:List ℕ):(grouped d v).length≤v.length:=by
  induction d generalizing v with
  | zero=>rfl
  | succ d ih=>
    apply (ih (groupLanes v)).trans
    simp only [groupLanes,List.length_map,pairs_size];omega

def packedHigh (n x:ℕ):ℕ:=(stages 6 1 n x % (18446744073709551615^2))/18446744073709551615

theorem packed_high_spec {n x:ℕ} (fit:x<2^n) (cap:n<4294967295):
    packedHigh n x=∑ i∈x.bitIndices.toFinset,i/64:=by
  let v:=binaryDigits n x
  let z:=grouped 6 v
  obtain ⟨len,bounded,packv,pop,sm⟩:=PrimeFourthFields.digit_spec n x fit
  have seq:=grouped_pack 6 1 (by decide) v bounded
  change v.length=n at len
  change pack 2 v=x at packv
  change stages 6 1 v.length (pack 2 v)=pack (18446744073709551615+1) z at seq
  rw [len,packv] at seq
  have zsum:=grouped_sum_all 6 v
  have zlen:=grouped_length_le 6 v
  change z.sum=v.sum at zsum;change z.length≤v.length at zlen
  change v.sum≤n at sm
  have vlow:z.sum≤n:=zsum ▸ sm
  have zlow:z.length≤n:=zlen.trans len.le
  have mom:laneMoment z≤n*n:=calc
    _ = linearWeight id 0 z:=by rw [weight_id,zero_mul,zero_add]
    _ ≤ z.length*z.sum:=by simpa using length_weight_bound z 0
    _ ≤ n*n:=Nat.mul_le_mul zlow vlow
  have exact_:=extract_lane_moment (q:=18446744073709551615) (v:=z) (by omega)
    (by have h:=Nat.mul_le_mul (show n≤4294967294 by omega) (show n≤4294967294 by omega);omega)
  rw [packedHigh,seq,exact_,←eval_binary_set (fun i=>i/64) n x fit]
  have wt:=grouped_weight 6 v id
  change linearWeight (fun i=>i/64) 0 v=linearWeight id 0 z at wt
  simp only [weight_id,zero_mul,zero_add] at wt
  exact wt.symm

#print axioms eval_binary_set
#print axioms packed_high_spec
end FourthKernel.Moments

