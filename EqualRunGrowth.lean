import SlidingFourBudget
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open SlidingFour Finset

def windowWeight (i:Fin 8):ℕ:=if i=0 then 0 else if i=1 then 553 else 1106
structure RunCertificate where
  potential:ℕ→ℕ
  max_potential:∀ j:ℕ,j<8192 → potential j≤4522
  dual:∀ j:ℕ,j<16384 → windowWeight (pairClass (j/1024))+potential (j/2)≤Nat.log2 ((gain 14 j)^64)+potential (j%8192)

noncomputable def edge (T:RunCertificate) (x:ℝ) (n:ℕ):ℕ:=T.potential (indexAt x (n+13)%8192)

theorem block_gain (x:ℝ) (n w:ℕ):gain w (indexAt x (n+w)%2^w)*area n (indexAt x n)≤
    area (n+w) (indexAt x (n+w)):=by
  let j:=indexAt x (n+w);let q:=j/2^w;let i:=j%2^w
  have h:i<2^w:=Nat.mod_lt _ (Nat.two_pow_pos w)
  have z:=gain_le w i (den n q) (den n (q+1))
  change gain w i*area n q≤((mat w i).act (ds n q)).1*((mat w i).act (ds n q)).2 at z
  rw [←at_block w n q i h,show 2^w*q+i=j from Nat.div_add_mod j _] at z
  have eq:q=indexAt x n:=index_truncate x n w
  exact eq ▸ z

theorem rank_step (x:ℝ) (n w:ℕ):
    Nat.log2 ((gain w (indexAt x (n+w)%2^w))^64)+rank x n≤rank x (n+w):=by
  let g:=gain w (indexAt x (n+w)%2^w)
  have gp:0<g:=by simp [g,gain]
  have ap:0<area n (indexAt x n):=Nat.mul_pos (positive _ _) (positive _ _)
  have ep:0<area (n+w) (indexAt x (n+w)):=Nat.mul_pos (positive _ _) (positive _ _)
  apply (Nat.le_log2 (pow_pos ep 64).ne').mpr
  rw [pow_add]
  apply (Nat.mul_le_mul (Nat.log2_self_le (pow_pos gp 64).ne') (Nat.log2_self_le (pow_pos ap 64).ne')).trans
  rw [←Nat.mul_pow];exact Nat.pow_le_pow_left (block_gain x n w) 64

theorem run_step (T:RunCertificate) (x:ℝ) (n:ℕ):
    windowWeight (cls x n)+edge T x n+rank x n≤rank x (n+14)+edge T x (n+1):=by
  let j:=indexAt x (n+14)
  have a:j/1024=indexAt x (n+4):=index_truncate x (n+4) 10
  have b:j/2=indexAt x (n+13):=index_truncate x (n+13) 1
  have d:=T.dual (j%16384) (Nat.mod_lt _ (by decide))
  have cc:pairClass (j%16384/1024)=cls x n:=by
    unfold cls pairClass
    apply Fin.ext
    change min (j%16384/1024%16) (15-j%16384/1024%16)=min (indexAt x (n+4)%16) (15-indexAt x (n+4)%16)
    rw [←a];omega
  have lo:T.potential (j%16384/2)=edge T x n:=by unfold edge;rw [←b];congr 1;omega
  have hi:T.potential (j%16384%8192)=edge T x (n+1):=by unfold edge;congr 1;change j%16384%8192=j%8192;omega
  rw [cc,lo,hi] at d
  have step:=rank_step x n 14
  change Nat.log2 ((gain 14 (j%16384))^64)+rank x n≤rank x (n+14) at step
  omega

noncomputable def balance (x:ℝ) (n:ℕ):ℕ:=∑ t∈range 14,rank x (n+t)
noncomputable def total (x:ℝ) (n:ℕ):ℕ:=∑ i:Fin 8,windowWeight i*visits x n i
noncomputable def constantWindows (x:ℝ) (n:ℕ):ℕ:=2*visits x n 0+visits x n 1

theorem balance_step (x:ℝ) (n:ℕ):balance x (n+1)+rank x n=balance x n+rank x (n+14):=by
  have a:=sum_range_succ' (f:=fun t:ℕ=>rank x (n+t)) 14
  have b:=sum_range_succ (fun t:ℕ=>rank x (n+t)) 14
  simpa only [balance,Nat.add_zero,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1] using a.symm.trans b

theorem total_next (x:ℝ) (n:ℕ):total x (n+1)=total x n+windowWeight (cls x n):=by
  simp only [total,visits,Nat.mul_add,sum_add_distrib]
  congr 1
  simp [mul_ite]

theorem run_balance (T:RunCertificate) (x:ℝ) (n:ℕ):total x n+edge T x 0+balance x 0≤balance x n+edge T x n:=by
  induction n with
  | zero=>simp [total,visits,Nat.add_comm]
  | succ n ih=>
    have h:=run_step T x n
    have eq:=balance_step x n
    rw [total_next]
    omega

theorem total_identity (x:ℝ) (n:ℕ):total x n+553*constantWindows x n=1106*n:=by
  induction n with
  | zero=>simp [total,constantWindows,visits]
  | succ n ih=>
    rw [total_next]
    simp only [constantWindows,visits] at *
    by_cases a:cls x n=0
    · simp [a,windowWeight,Fin.zero_ne_one] at *;omega
    · by_cases b:cls x n=1
      · simp [a,b,windowWeight] at *;omega
      · simp [a,b,windowWeight] at *;omega

theorem constant_lower (T:RunCertificate) {x:ℝ} {c:ℕ} (cap:∀ k:ℕ,rank x k≤64*(k+c)) (n:ℕ):
    210*n≤553*constantWindows x n+(896*(14+c)+4522):=by
  have bank:balance x n≤14*(64*(n+14+c)):=by
    unfold balance
    calc
      _ ≤ ∑ _t∈range 14,64*(n+14+c):=by
        apply sum_le_sum
        intro j hj
        apply (cap (n+j)).trans
        have small:=mem_range.mp hj
        omega
      _ = _:=by simp
  have end_:edge T x n≤4522:=T.max_potential _ (Nat.mod_lt _ (by decide))
  have step:=run_balance T x n
  have id:=total_identity x n
  omega

#print axioms run_step
#print axioms total_identity
#print axioms constant_lower
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency

