import ReversalPrefixGrowth
namespace MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour
open Finset

def pairClass (v:ℕ):Fin 8:=⟨min (v%16) (15-v%16),by have h:=Nat.mod_lt v (by decide : 0<16);omega⟩
def reward (i:Fin 8):ℕ:=[0,863,445,401,545,690,836,343][i.val]?.getD 0
def potential (v:ℕ):ℕ:=[947,704,601,609,426,390,406,480,148,72,0,48,72,57,145,234,610,486,378,408,323,278,338,425,450,368,350,391,499,478,758,782,666,520,358,380,256,206,247,330,229,140,79,124,194,164,281,400,374,259,167,182,158,116,190,266,381,319,294,330,648,618,687,846,846,687,618,648,330,294,319,381,266,190,116,158,182,167,259,374,400,281,164,194,124,79,140,229,330,247,206,256,380,358,520,666,782,758,478,499,391,350,368,450,425,338,278,323,408,378,486,610,234,145,57,72,48,0,72,148,480,406,390,426,609,601,704,947][v]?.getD 0
theorem reward_sum:(∑ i:Fin 8,reward i)=4123:=by decide +kernel
theorem reward_zero:reward 0=0:=by decide
theorem potential_max:∀ i:Fin 128,potential i≤947:=by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 8000000 in
theorem dual:∀ i:Fin 256,reward (pairClass (i.val/16))+potential (i.val/2)≤
    Nat.log2 ((gain 8 i.val)^64)+potential (i.val%128):=by decide +kernel

noncomputable def cls (x:ℝ) (n:ℕ):Fin 8:=pairClass (indexAt x (n+4))
noncomputable def boundary (x:ℝ) (n:ℕ):ℕ:=potential (indexAt x (n+7)%128)
noncomputable def rank (x:ℝ) (n:ℕ):ℕ:=Nat.log2 ((area n (indexAt x n))^64)

theorem gain_step (x:ℝ) (n:ℕ):
    gain 8 (indexAt x (n+8)%256)*area n (indexAt x n)≤area (n+8) (indexAt x (n+8)):=by
  let j:=indexAt x (n+8)
  let q:=j/2^8
  let i:=j%2^8
  have h:i<2^8:=Nat.mod_lt _ (by decide)
  have step:=gain_le 8 i (den n q) (den n (q+1))
  change gain 8 i*area n q≤((mat 8 i).act (ds n q)).1*((mat 8 i).act (ds n q)).2 at step
  rw [←at_block 8 n q i h] at step
  have full:2^8*q+i=j:=Nat.div_add_mod j _
  rw [full] at step
  have eq:q=indexAt x n:=index_truncate x n 8
  exact eq ▸ step

theorem rank_budget (x:ℝ) (n:ℕ):
    reward (cls x n)+boundary x n+rank x n≤rank x (n+8)+boundary x (n+1):=by
  let j:=indexAt x (n+8)
  have a:j/16=indexAt x (n+4):=index_truncate x (n+4) 4
  have b:j/2=indexAt x (n+7):=index_truncate x (n+7) 1
  let u:Fin 256:=⟨j%256,Nat.mod_lt _ (by decide)⟩
  have d:=dual u
  have cc:pairClass (u.val/16)=cls x n:=by
    unfold cls pairClass
    apply Fin.ext
    change min (j%256/16%16) (15-j%256/16%16)=min (indexAt x (n+4)%16) (15-indexAt x (n+4)%16)
    rw [←a];omega
  have ll:potential (u.val/2)=boundary x n:=by unfold boundary;rw [←b];congr 1;change j%256/2=j/2%128;omega
  have rr:potential (u.val%128)=boundary x (n+1):=by unfold boundary;congr 1;change j%256%128=j%128;omega
  rw [cc,ll,rr] at d
  have gp:0<gain 8 u.val:=by simp [gain]
  have ap:0<area n (indexAt x n):=Nat.mul_pos (positive _ _) (positive _ _)
  have ep:0<area (n+8) j:=Nat.mul_pos (positive _ _) (positive _ _)
  have h:2^(Nat.log2 ((gain 8 u.val)^64)+rank x n)≤(area (n+8) j)^64:=by
    rw [pow_add]
    have k:=Nat.mul_le_mul (Nat.log2_self_le (pow_pos gp 64).ne') (Nat.log2_self_le (pow_pos ap 64).ne')
    apply k.trans
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (gain_step x n) 64
  have step:= (Nat.le_log2 (pow_pos ep 64).ne').mpr h
  change Nat.log2 ((gain 8 u.val)^64)+rank x n ≤rank x (n+8) at step
  omega

#print axioms dual
#print axioms rank_budget
end MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour
