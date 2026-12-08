import EveryRunWord
import SmallDenRunFrequency
import ReversalCensus
namespace MinkowskiSeparation.MixedGrowth.Chords
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.RunGrowth

def descent (n i:ℕ):ℕ→ℕ
  | 0=>i
  | k+1=>reversedChild (n+k) (descent n i k)

theorem descent_reversed {n i:ℕ} (rev:reversedEdge n i) (k:ℕ) :
    reversedEdge (n+k) (descent n i k) := by
  induction k with
  | zero=>exact rev
  | succ k ih=>exact child_on_edge ih

theorem descent_parent (n i k t:ℕ):
    descent n i (k+t)/2^t=descent n i k := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [show k+(t+1)=(k+t)+1 by omega,descent,pow_succ',←Nat.div_div_eq_div_mul,child_parent,ih]

theorem run_parent (bit:Bool) (r:ℕ) (rs:List ℕ) : index bit (r::rs)/2^r=index (!bit) rs := by
  have p:0<2^r:=(Nat.two_pow_pos r)
  have i (j h:ℕ) (lt:h<2^r) : (j*2^r+h)/2^r=j:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt lt,Nat.zero_add]
  cases bit <;> apply i <;> simp

theorem positive_den (rs:List ℕ) (pos:∀ r∈rs,0<r):0<(den rs).2 ∧ 0<(den rs).1 := by
  induction rs with
  | nil=>decide
  | cons r rs ih=>
    obtain ⟨a,b⟩:=ih (fun t ht=>pos t (List.mem_cons_of_mem _ ht))
    change 0 < (den rs).1 ∧ 0 < r*(den rs).1+(den rs).2
    exact ⟨b,by omega⟩

theorem head_ratio (bit:Bool) (r:ℕ) (rs:List ℕ) (p:0<r) (pos:∀ u∈rs,0<u):
    let n:=(r::rs).sum
    let j:=index bit (r::rs)
    r*min (mesh n j).b (mesh n j).d < max (mesh n j).b (mesh n j).d := by
  have all_:∀ u∈r::rs,0<u:=List.forall_mem_cons.mpr ⟨p,pos⟩
  dsimp only
  rw [minimum _ _ all_,maximum _ _ all_]
  exact Nat.lt_add_of_pos_right (positive_den rs pos).1

theorem long_prefix (rs:List ℕ) (bit:Bool) (pos:∀ r∈rs,0<r) {T:ℕ} (many:T < long rs) :
    ∃ m j, T < m ∧ m≤rs.sum ∧ index bit rs/2^(rs.sum-m)=j ∧
      5*min (mesh m j).b (mesh m j).d < max (mesh m j).b (mesh m j).d := by
  induction rs generalizing bit with
  | nil=>simp [long] at many
  | cons r rs ih=>
    have rp:=pos r (by simp)
    have tail:∀ u∈rs,0<u:=fun u h=>pos u (by simp [h])
    by_cases big:5≤r
    · have mass:long (r::rs)≤(r::rs).sum:=by have:=split_digits (r::rs);omega
      have h:=head_ratio bit r rs rp tail
      dsimp only at h
      exact ⟨_,_,many.trans_le mass,le_rfl,by simp,
        (Nat.mul_le_mul_right _ big).trans_lt h⟩
    · have same:long (r::rs)=long rs:=by simp [long,show r≤4 by omega]
      obtain ⟨m,j,late,early,par,ratio⟩:=ih (!bit) tail (same ▸ many)
      refine ⟨m,j,late,by simp only [List.sum_cons];omega,?_,ratio⟩
      rw [show (r::rs).sum-m=r+(rs.sum-m) by simp only [List.sum_cons];omega,
        pow_add,←Nat.div_div_eq_div_mul,run_parent,par]

theorem recurrent_five_ratio {n i:ℕ} (rev:reversedEdge n i) (T:ℕ):
    ∃ m j, T < m ∧ reversedEdge m j ∧
      5*min (mesh m j).b (mesh m j).d < max (mesh m j).b (mesh m j).d := by
  let N:=6300+101*(n+T+1)
  have large:max n T*100 < N:=by dsimp [N];omega
  let k:=N-n
  have lev:n+k=N:=by dsimp [k,N];omega
  let a:=descent n i k
  have row:reversedEdge N a:=lev ▸ descent_reversed rev k
  obtain ⟨bit,rs,pos,len,code⟩:=represent N a row.1
  have mn:=minimum rs bit pos
  rw [len,code] at mn
  have area:=reversed_edge_area row
  change (mesh N a).b*(mesh N a).d+_+_ ≤ 2^N at area
  have sq:(min (mesh N a).b (mesh N a).d)^2≤(mesh N a).b*(mesh N a).d:=by
    rw [pow_two];exact Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have low:(den rs).2^2 ≤ 4*2^rs.sum:=by rw [←mn,len];omega
  have mass:=explicit_threshold pos (by dsimp [N] at len;omega) low
  obtain ⟨m,j,late,stop,parent,ratio⟩:=long_prefix rs bit pos (T:=max n T) (by omega)
  rw [len,code] at parent
  let h:=m-n
  let t:=N-m
  have mh:n+h=m:=by dsimp [h];omega
  have total:h+t=k:=by dsimp [h,t,k];omega
  have idx:descent n i h=j:=by
    have c:=descent_parent n i h t
    rw [total] at c
    exact c.symm.trans parent
  exact ⟨m,j,by omega,mh ▸ idx ▸ descent_reversed rev h,ratio⟩

#print axioms descent_parent
#print axioms long_prefix
#print axioms recurrent_five_ratio
end MinkowskiSeparation.MixedGrowth.Chords

