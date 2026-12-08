import EqualRunDigits
import RunContinuantGrowth
import EveryRunWord
namespace MinkowskiSeparation.RunGrowth.Continuant
open MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency

def appendRun (bit:Bool) (p t:ℕ):ℕ:=p*2^t+(if bit then 2^t-1 else 0)
def insideCount (w:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,j=>insideCount w n (j/2)+(if w≤n+1 then equalSuffix w j else 0)

theorem append_div (bit:Bool) (p t:ℕ):appendRun bit p (t+1)/2=appendRun bit p t:=by
  have h:0<2^t:=Nat.two_pow_pos _
  cases bit <;> simp only [appendRun,pow_succ,Bool.false_eq_true,if_true,if_false,add_zero,←Nat.mul_assoc] <;> omega

theorem word_parity (bit:Bool) {r:ℕ} (rp:0<r) (rs:List ℕ):
    index bit (r::rs)%2=if bit then 1 else 0:=by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero rp.ne'
  have h:0<2^t:=Nat.two_pow_pos _
  cases bit <;> simp only [index,pow_succ,Bool.false_eq_true,if_true,if_false,add_zero,←Nat.mul_assoc] <;> omega

private theorem end_marker {w p n t:ℕ} {bit:Bool} (width:w=3 ∨ w=4)
    (opp:n=0 ∨ p%2=(if bit then 0 else 1)):
    (if w≤n+(t+1) then equalSuffix w (appendRun bit p (t+1)) else 0)=(if w≤t+1 then 1 else 0):=by
  by_cases full:w≤t+1
  · have yes:w≤n+(t+1):=by omega
    rw [if_pos yes,if_pos full]
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le full
    have pp:0<2^k:=Nat.two_pow_pos _
    unfold equalSuffix appendRun
    rw [hk,pow_add]
    cases bit <;> rcases width with rfl|rfl <;> norm_num [←Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] <;> simp only [←Nat.mul_assoc] <;> omega
  · by_cases enough:w≤n+(t+1)
    · have parity:=opp.resolve_left (by omega)
      rw [if_pos enough,if_neg full]
      rcases width with rfl|rfl <;> have small:t≤2:=by omega
      all_goals interval_cases t <;> cases bit <;> norm_num [equalSuffix,appendRun] at * <;> omega
    · simp [enough,full]

theorem count_append {p n:ℕ} (bit:Bool) (t:ℕ) {w:ℕ} (width:w=3 ∨ w=4)
    (opp:n=0 ∨ p%2=(if bit then 0 else 1)):
    insideCount w (n+t) (appendRun bit p t)=insideCount w n p+(t+1-w):=by
  induction t with
  | zero=>cases bit <;> rcases width with rfl|rfl <;> simp [appendRun]
  | succ t ih=>
    rw [show n+(t+1)=(n+t)+1 by omega,insideCount,append_div,ih]
    have marker:=end_marker (t:=t) width opp
    rw [show n+t+1=n+(t+1) by omega,marker]
    split <;> omega

theorem run_word_exact {w:ℕ} (width:w=3 ∨ w=4) (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r):
    insideCount w rs.sum (index bit rs)=(rs.map (fun r=>r+1-w)).sum:=by
  induction rs generalizing bit with
  | nil=>rfl
  | cons r rs ih=>
    have tail:∀ t∈rs,0<t:=fun t ht=>pos t (List.mem_cons_of_mem _ ht)
    have opp:rs.sum=0 ∨ index (!bit) rs%2=(if bit then 0 else 1):=by
      cases rs with
      | nil=>exact Or.inl rfl
      | cons q qs=>
        apply Or.inr
        have par:=word_parity (!bit) (tail q List.mem_cons_self) qs
        cases bit <;> exact par
    change insideCount w (r+rs.sum) (appendRun bit (index (!bit) rs) r)=r+1-w+(rs.map _).sum
    rw [Nat.add_comm r rs.sum,count_append bit r width opp,ih (!bit) tail,Nat.add_comm]

theorem repeats_count (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r):repeats rs=
    insideCount 3 rs.sum (index bit rs)+insideCount 4 rs.sum (index bit rs):=by
  rw [run_word_exact (Or.inl rfl) rs bit pos,run_word_exact (Or.inr rfl) rs bit pos]
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have tail:=ih (fun t ht=>pos t (List.mem_cons_of_mem _ ht))
    simp only [repeats,List.map_cons,List.sum_cons] at *
    omega

#print axioms count_append
#print axioms repeats_count
end MinkowskiSeparation.RunGrowth.Continuant

