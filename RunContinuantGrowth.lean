import RunWordMesh
namespace MinkowskiSeparation.RunGrowth.Continuant
def form (Q P:ℕ):ℕ:=min (1000000*Q+366025*P) (880663*Q+644690*P)
def weight (r:ℕ):ℕ:=if r=1 then 2 else if r=2 then 4 else 5
def score (rs:List ℕ):ℕ:=(rs.map weight).sum
def repeats (rs:List ℕ):ℕ:=(rs.map fun r=>(r-2)+(r-3)).sum
def rate:ℚ:=6227/5000

theorem score_balance (rs:List ℕ) (pos:∀ r∈rs,0<r):score rs+repeats rs=2*rs.sum:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have rp:=pos r List.mem_cons_self
    have tail:=ih (fun t ht=>pos t (List.mem_cons_of_mem _ ht))
    simp only [score,repeats,List.map_cons,List.sum_cons] at *
    have item:weight r+((r-2)+(r-3))=2*r:=by
      by_cases o:r=1 <;> by_cases t:r=2 <;> simp [weight,o,t] <;> omega
    omega

private theorem short {r Q P:ℕ} (rp:0<r) (small:r≤3) (ord:P≤Q):
    6227^weight r*form Q P≤5000^weight r*form (r*Q+P) Q:=by
  interval_cases r <;> norm_num [form,weight] <;> omega

theorem one_run {r Q P:ℕ} (rp:0<r) (ord:P≤Q):
    6227^weight r*form Q P≤5000^weight r*form (r*Q+P) Q:=by
  by_cases small:r≤3
  · exact short rp small ord
  · have old:=short (r:=3) (by decide) (by decide) ord
    have le:3*Q+P≤r*Q+P:=by gcongr;omega
    have mono:form (3*Q+P) Q≤form (r*Q+P) Q:=by unfold form;gcongr
    have eq:weight r=weight 3:=by simp [weight,show r≠1 by omega,show r≠2 by omega]
    rw [eq];exact old.trans (Nat.mul_le_mul_left _ mono)

theorem accumulated (rs:List ℕ) (pos:∀ r∈rs,0<r):
    6227^score rs*form 1 1≤5000^score rs*form (den rs).1 (den rs).2:=by
  induction rs with
  | nil=>simp [score,den]
  | cons r rs ih=>
    have tail:∀ t∈rs,0<t:=fun t ht=>pos t (List.mem_cons_of_mem _ ht)
    have gain:=one_run (pos r List.mem_cons_self) (order rs tail)
    have prev:=ih tail
    simp only [score,List.map_cons,List.sum_cons,pow_add,den]
    change 6227^weight r*6227^score rs*form 1 1≤5000^weight r*5000^score rs*form (r*(den rs).1+(den rs).2) (den rs).1
    calc
      _ ≤ 6227^weight r*(5000^score rs*form (den rs).1 (den rs).2):=by rw [mul_assoc];exact Nat.mul_le_mul_left _ prev
      _ = 5000^score rs*(6227^weight r*form (den rs).1 (den rs).2):=by ring
      _ ≤ _:=by
        have h:=Nat.mul_le_mul_left (5000^score rs) gain
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem lower_den (rs:List ℕ) (pos:∀ r∈rs,0<r):rate^score rs≤((den rs).1:ℚ):=by
  have ord:=order rs pos
  have upper:form (den rs).1 (den rs).2≤form 1 1*(den rs).1:=by norm_num [form];omega
  have low:6227^score rs≤5000^score rs*(den rs).1:=by
    apply Nat.le_of_mul_le_mul_right (c:=form 1 1) _ (by decide)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using (accumulated rs pos).trans (Nat.mul_le_mul_left _ upper)
  unfold rate;rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (by simpa only [mul_comm] using low : 6227^score rs≤(den rs).1*5000^score rs)

#print axioms one_run
#print axioms lower_den
end MinkowskiSeparation.RunGrowth.Continuant

