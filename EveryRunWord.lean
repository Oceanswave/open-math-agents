import RunWordMesh
namespace MinkowskiSeparation.RunGrowth
private theorem stretch (bit:Bool) (r:ℕ) (rs:List ℕ) :
    index bit ((r+1)::rs)=2*index bit (r::rs)+(if bit then 1 else 0):=by
  cases bit
  · simp only [index,Bool.not_false,Bool.false_eq_true,if_false,Nat.add_zero,pow_succ];ring
  · simp only [index,Bool.not_true,Bool.true_eq,if_true,pow_succ,←Nat.mul_assoc]
    have pos:0<(2:ℕ)^r:=by positivity
    omega

theorem represent (n i:ℕ) (size:i < 2^n) :
    ∃ bit:Bool,∃ rs:List ℕ,(∀ r∈rs,0<r) ∧ rs.sum=n ∧ index bit rs=i:=by
  induction n generalizing i with
  | zero=>
    have z:i=0:=by simpa using size
    exact ⟨false,[],by simp,by simp,z ▸ rfl⟩
  | succ n ih=>
    have small:i/2 < 2^n:=by rw [pow_succ] at size;omega
    obtain ⟨last,rs,pos,len,code⟩:=ih (i/2) small
    obtain ⟨bit,expr⟩ : ∃ bit:Bool,2*(i/2)+(if bit then 1 else 0)=i:=by
      rcases Nat.mod_two_eq_zero_or_one i with even|odd
      · exact ⟨false,by simp;omega⟩
      · exact ⟨true,by simp;omega⟩
    by_cases same:last=bit
    · subst last
      cases rs with
      | nil=>
        refine ⟨bit,[1],by simp,by simpa using congrArg Nat.succ len,?_⟩
        have z:i/2=0:=code.symm
        cases bit <;> simpa [index,z] using expr
      | cons r rs=>
        refine ⟨bit,(r+1)::rs,?_,?_,?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with h|h
          · omega
          · exact pos _ (List.mem_cons_of_mem _ h)
        · simp only [List.sum_cons] at len ⊢;omega
        · rw [stretch,code,expr]
    · have flip:(!bit)=last:=by revert same;cases bit <;> cases last <;> decide
      refine ⟨bit,1::rs,?_,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with h|h
        · omega
        · exact pos _ h
      · simp [len,Nat.add_comm]
      · simpa [index,flip,code,Nat.mul_comm] using expr

end MinkowskiSeparation.RunGrowth

