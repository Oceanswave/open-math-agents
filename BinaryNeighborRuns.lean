import EveryRunWord
namespace MinkowskiSeparation.RunGrowth

private def w (r:ℕ) := if r≤4 then 0 else r

private theorem weight_step (r:ℕ) : w r ≤ w (r+1) ∧ w (r+1) ≤ w r+5:=by
  unfold w
  split <;> split <;> omega

theorem complement_code (bit:Bool) (rs:List ℕ) :
    index bit rs+index (!bit) rs+1=2^rs.sum:=by
  induction rs generalizing bit with
  | nil=>rfl
  | cons r rs ih=>
    have pos:0<(2:ℕ)^r:=by positivity
    have carry:2^r-1+1=(2:ℕ)^r:=by omega
    have h:=congrArg (·*(2:ℕ)^r) (ih false)
    simp only [Bool.not_false] at h
    cases bit <;> simp only [index,List.sum_cons,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_false,if_true,Nat.add_zero,pow_add] <;>
      nlinarith only [h,carry]

private theorem inc_zero (r:ℕ) (rs:List ℕ) (pos:0<r) (tail:∀ t∈rs,0<t) :
    ∃ ts:List ℕ,(∀ t∈ts,0<t) ∧ ts.sum=(r::rs).sum ∧ index true ts=index false (r::rs)+1 ∧
      long (r::rs)≤long ts+5 ∧ long ts≤long (r::rs)+5:=by
  cases r with
  | zero=>omega
  | succ s=>
    cases s with
    | zero=>
      cases rs with
      | nil=>exact ⟨[1],by simp,by decide,by decide,by decide,by decide⟩
      | cons t ss=>
        obtain ⟨lo,hi⟩:=weight_step t
        have h:0<(2:ℕ)^t:=by positivity
        refine ⟨(t+1)::ss,?_,?_,?_,?_,?_⟩
        · simpa only [List.forall_mem_cons] using And.intro (Nat.zero_lt_succ _) (fun j hj=>tail j (List.mem_cons_of_mem _ hj))
        · simp only [List.sum_cons];omega
        · simp only [index,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,Nat.add_zero,
            pow_succ,←Nat.mul_assoc,Nat.add_mul];omega
        · change w 1+(w t+long ss)≤w (t+1)+long ss+5
          have z:w 1=0:=rfl
          omega
        · change w (t+1)+long ss≤w 1+(w t+long ss)+5
          omega
    | succ t=>
      obtain ⟨lo,hi⟩:=weight_step (t+1)
      refine ⟨1::(t+1)::rs,?_,?_,?_,?_,?_⟩
      · simp only [List.forall_mem_cons];exact ⟨by decide,by omega,tail⟩
      · simp only [List.sum_cons];omega
      · simp [index,pow_succ,Nat.mul_assoc]
      · change w (t+1+1)+long rs≤w 1+(w (t+1)+long rs)+5
        omega
      · change w 1+(w (t+1)+long rs)≤w (t+1+1)+long rs+5
        have z:w 1=0:=rfl
        omega

theorem successor_runs {bit:Bool} {rs:List ℕ} (pos:∀ t∈rs,0<t)
    (room:index bit rs+1<2^rs.sum) :
    ∃ b:Bool,∃ ts:List ℕ,(∀ t∈ts,0<t) ∧ ts.sum=rs.sum ∧
      index b ts=index bit rs+1 ∧ long rs≤long ts+5 ∧ long ts≤long rs+5:=by
  cases rs with
  | nil=>simp [index] at room
  | cons r rs=>
    obtain ⟨rp,tp⟩:=List.forall_mem_cons.mp pos
    cases bit with
    | false=>
      obtain ⟨ts,h⟩:=inc_zero r rs rp tp
      exact ⟨true,ts,h⟩
    | true=>
      cases rs with
      | nil=>
        have eq:=complement_code true [r]
        simp [index] at eq room
        omega
      | cons t ss=>
        obtain ⟨tpos,tRest⟩:=List.forall_mem_cons.mp tp
        obtain ⟨ts,positive,len,code,left,right⟩:=inc_zero t ss tpos tRest
        refine ⟨false,r::ts,List.forall_mem_cons.mpr ⟨rp,positive⟩,?_,?_,?_,?_⟩
        · simp only [List.sum_cons,len]
        · change index true ts*2^r+0=index false (t::ss)*2^r+(2^r-1)+1
          rw [code,Nat.add_mul,Nat.one_mul,Nat.add_zero]
          have pp:0<(2:ℕ)^r:=by positivity
          omega
        · change w r+long (t::ss)≤w r+long ts+5
          omega
        · change w r+long ts≤w r+long (t::ss)+5
          omega

theorem predecessor_runs {bit:Bool} {rs:List ℕ} (pos:∀ t∈rs,0<t)
    (room:0 < index bit rs) :
    ∃ b:Bool,∃ ts:List ℕ,(∀ t∈ts,0<t) ∧ ts.sum=rs.sum ∧
      index b ts+1=index bit rs ∧ long rs≤long ts+5 ∧ long ts≤long rs+5:=by
  have eq:=complement_code bit rs
  have ok:index (!bit) rs+1<2^rs.sum:=by omega
  obtain ⟨b,ts,positive,len,inc,left,right⟩:=successor_runs pos ok
  have back:=complement_code b ts
  rw [len] at back
  exact ⟨!b,ts,positive,len,by omega,left,right⟩
#print axioms successor_runs
#print axioms predecessor_runs
end MinkowskiSeparation.RunGrowth

