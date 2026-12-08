import OneSidedBirthBound
open private MinkowskiLocalSlopes.Mesh.Orbit.den_sum from DyadicFiber
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold OMA.S_oeis_a048820 Set

def SmallStep (f:ℝ→ℝ) (h:ℕ) (x:ℝ):Prop:=
  ∃ p q:ℕ,0 < p ∧ p < q ∧ p.Coprime q ∧ x=(p:ℝ)/q ∧ |f x-x|<1/(8*(q:ℝ)^(h+3))

private theorem budget {q:ℕ} (q2:2≤q) (h:ℕ):(h+5)*q+5≤8*q^(h+1):=by
  induction h with
  | zero=>simp;omega
  | succ h ih=>
    rw [pow_succ]
    have dbl:=Nat.mul_le_mul_left (8*q^(h+1)) q2
    have iq:q≤(h+5)*q:=Nat.le_mul_of_pos_left _ (by omega)
    have grow:=Nat.mul_le_mul_right 2 ih
    rw [Nat.add_mul] at *
    nlinarith only [ih,dbl,grow,iq]

theorem image_chart {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} {p q:ℕ}
    (pp:0<p) (pq:p<q) (cop:p.Coprime q) (rep:x=(p:ℝ)/q) (h:ℕ):
    ∃ i N:ℕ,0 < i ∧ i < 2^N ∧ i.Coprime (2^N) ∧ N≤q ∧ f x=(i:ℝ)/2^N ∧
      (f x≠x → 1≤((2:ℝ)^N*q)*|f x-x|) ∧
      ∀ y∈Icc (0:ℝ) 1,|y-x|<1/(8*(q:ℝ)^(h+3)) →
        |f y-f x|<1/(8*((2:ℝ)^N)^(h+1+3)) ∧ (2:ℝ)^(N+((h+5)*q+4))*|f y-f x|≤1:=by
  have qp:0 < q:=pp.trans pq
  have q2:2≤q:=by omega
  have qr:0 < (q:ℝ):=by exact_mod_cast qp
  obtain ⟨n,j,sz,at_,denom⟩:=reduced_birth pp pq cop
  obtain ⟨fit,ld,rd⟩:=birth_neighbors sz denom
  let N:=n+1
  let i:=2*j+1
  let t:=(h+5)*q+4
  have birth:point N i=x:=at_.trans rep.symm
  have np:N≤q:=by
    have orig:=MinkowskiLocalSlopes.Mesh.Orbit.den_sum n j sz
    rw [den_mid] at denom
    change (vertex n j).2+(vertex n (j+1)).2=q at denom
    dsimp only [N];omega
  have ip:0 < i:=by dsimp [i];omega
  have im:i < 2^N:=by dsimp [i,N];rw [pow_succ];omega
  have atHeight:=mesh_value hf im.le
  have encoded:f x=(i:ℝ)/2^N:=birth ▸ atHeight.2
  have odd:i.Coprime (2^N):=(Nat.coprime_two_right.mpr (by exact Nat.odd_iff.mpr (by dsimp [i];omega))).pow_right N
  refine ⟨i,N,ip,im,odd,np,encoded,?_,?_⟩
  · intro same
    have ne:f (point N i)≠point N i:=by rwa [birth]
    have gap:=displaced_vertex hf im.le ne
    change den N i=q at denom
    rwa [denom,birth] at gap
  intro y unit dx
  have allowed:q^2*(t+1)≤8*q^(h+3):=by
    have z:=Nat.mul_le_mul_left (q^2) (budget q2 h)
    rw [show h+3=h+1+2 by omega,pow_add]
    dsimp only [t]
    nlinarith only [z]
  have close:|y-point N i|<1/((q:ℝ)^2*(t+1)):=by
    rw [birth]
    exact dx.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast allowed))
  have flat:=flat_near_vertex hf fit denom ld rd unit t close
  change (2:ℝ)^(N+t)*|f y-f (point N i)|≤1 at flat
  rw [birth] at flat
  have scale:3+N*(h+4) < N+t:=by
    have v:=Nat.mul_le_mul_left (h+3) np
    dsimp only [t];nlinarith only [v]
  have upper:8*((2:ℝ)^N)^(h+1+3) < 2^(N+t):=by
    rw [←pow_mul,show h+1+3=h+4 by omega,show (8:ℝ)=2^3 by norm_num,←pow_add]
    exact pow_lt_pow_right₀ (by norm_num) scale
  refine ⟨?_,flat⟩
  have numeric:|f y-f x|≤1/(2:ℝ)^(N+t):=(le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  apply numeric.trans_lt
  exact one_div_lt_one_div_of_lt (by positivity) upper

theorem amplify_step {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ} {h:ℕ}
    (init:SmallStep f h x):
    SmallStep f (h+1) (f x) ∧ |f (f x)-f x| ≤ |f x-x|/2:=by
  obtain ⟨p,q,pp,pq,cop,rep,dx⟩:=init
  have qp:0<q:=pp.trans pq
  have qr:0<(q:ℝ):=by exact_mod_cast qp
  let t:=(h+5)*q+4
  obtain ⟨i,N,ip,im,odd,_,encoded,displaced,chart⟩:=image_chart hf pp pq cop rep h
  have unit:f x∈Icc (0:ℝ) 1:=by
    rw [encoded];exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast im.le)⟩
  obtain ⟨next,flat⟩:=chart _ unit dx
  change (2:ℝ)^(N+t)*|f (f x)-f x|≤1 at flat
  refine ⟨⟨i,2^N,ip,im,odd,by simpa using encoded,by simpa using next⟩,?_⟩
  by_cases same:f x=x
  · rw [same,same];simp
  · have gap:=displaced same
    have big:2*q≤2^t:=by
      have qt:q+1≤t:=by dsimp [t];nlinarith only [Nat.zero_le (h*q)]
      have z: q≤2^q:=(show q < 2^q from Nat.lt_two_pow_self).le
      have v:=Nat.pow_le_pow_right (by decide : 0 < 2) qt
      rw [pow_succ] at v
      omega
    have br:(2:ℝ)*q≤2^t:=by exact_mod_cast big
    rw [pow_add] at flat
    apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    by_contra! gt
    have v:=mul_lt_mul_of_pos_left gt (mul_pos (by positivity : 0 < (2:ℝ)^N) qr)
    have u:=mul_le_mul_of_nonneg_left br (mul_nonneg (by positivity : 0≤(2:ℝ)^N) (abs_nonneg (f (f x)-f x)))
    nlinarith only [flat,gap,v,u]

#print axioms amplify_step
end MinkowskiSeparation.MixedGrowth

