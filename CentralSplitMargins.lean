import CoarsestFixedMediant
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh Set OMA.S_oeis_a048820 Bisection Chords Chords.BirthFan

theorem coarsest_split {l u:ℝ} (lp:0<l) (up:u<1) (lu:l<u):
    ∃n i:ℕ,i<2^n ∧ (i:ℝ)/2^n≤l ∧ u≤((i:ℝ)+1)/2^n ∧
      ((2*i+1:ℕ):ℝ)/2^(n+1)∈Ioo l u:=by
  obtain ⟨m,k,odd,bl,kl,kr,br⟩:=Orbit.coarsest lp up lu
  cases m with
  | zero=>
    simp only [pow_zero,one_mul] at kl kr
    have a:0<k:=by exact_mod_cast lp.trans kl
    have b:k<1:=by exact_mod_cast kr.trans up
    omega
  | succ n=>
    obtain ⟨i,rfl⟩:∃i:ℕ,k=2*i+1:=⟨k/2,by omega⟩
    have nn:0<(2:ℝ)^n:=by positivity
    have p:0<(2:ℝ)^(n+1):=by positivity
    have hi:((2*i+1:ℕ):ℝ)<(2:ℝ)^(n+1):=kr.trans (by simpa using mul_lt_mul_of_pos_left up p)
    have fit:2*i+1<2^(n+1):=by exact_mod_cast hi
    rw [pow_succ] at fit
    refine ⟨n,i,by omega,(div_le_iff₀ nn).mpr ?_,(le_div_iff₀ nn).mpr ?_,(lt_div_iff₀ p).mpr ?_,(div_lt_iff₀ p).mpr ?_⟩
    · rw [pow_succ] at bl;push_cast at bl;nlinarith only [bl]
    · rw [pow_succ] at br;push_cast at br;nlinarith only [br]
    · linarith only [kl,mul_comm l ((2:ℝ)^(n+1))]
    · linarith only [kr,mul_comm u ((2:ℝ)^(n+1))]

theorem central_is_mediant (n i:ℕ):centralValue n i =
    ((mesh n i).a+(mesh n i).c:ℝ)/((mesh n i).b+(mesh n i).d:ℝ):=by
  simp only [centralValue,point,odd_vertex,add,mesh,Nat.cast_add]

def splitClear (n i p q D:ℕ):Prop:=
  let M:=2^n;let W:=(ageFromBits D+4)*q
  W*i*q+M≤W*M*p ∧ W*M*p+M≤W*(i+1)*q

theorem split_margins {l u:ℝ} (sl:Separated l) (su:Separated u) {n i p q D:ℕ}
    (qp:0<q) (big:12≤D) (small:q<2^D) (seed:(p:ℝ)/q∈Ioo (5/12:ℝ) (3/7))
    (left:(i:ℝ)/2^n≤l) (right:u≤((i:ℝ)+1)/2^n) (hit:(p:ℝ)/q∈Ioo l u):
    splitClear n i p q D:=by
  let A:ℝ:=(ageFromBits D:ℝ)+4
  let M:ℝ:=2^n
  have Mp:0<M:=by dsimp[M];positivity
  have Q:0<(q:ℝ):=by exact_mod_cast qp
  have AP:0≤A*(q:ℝ)^2:=by dsimp[A];positivity
  have G:=coarse_separation sl qp big small seed
  have H:=coarse_separation su qp big small seed
  rw [abs_of_nonpos (sub_nonpos.mpr hit.1.le)] at G
  rw [abs_of_nonneg (sub_nonneg.mpr hit.2.le)] at H
  change 1≤A*(q:ℝ)^2* -(l-(p:ℝ)/q) at G
  change 1≤A*(q:ℝ)^2*(u-(p:ℝ)/q) at H
  have v:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ Q.ne'
  have L: (i:ℝ)≤M*l:=by simpa [M,mul_comm l] using (div_le_iff₀ Mp).mp left
  have R:M*u≤(i:ℝ)+1:=by simpa [M,mul_comm u] using (le_div_iff₀ Mp).mp right
  have vg:=congrArg (fun t:ℝ=>A*M*q*t) v
  have Z:A*q*i*q+M≤A*q*M*p:=by nlinarith only [mul_le_mul_of_nonneg_left G Mp.le,mul_le_mul_of_nonneg_left L AP,vg]
  have Y:A*q*M*p+M≤A*q*((i:ℝ)+1)*q:=by nlinarith only [mul_le_mul_of_nonneg_left H Mp.le,mul_le_mul_of_nonneg_left R AP,vg]
  dsimp only [A,M] at Z Y
  unfold splitClear
  exact ⟨by exact_mod_cast Z,by exact_mod_cast Y⟩

#print axioms coarsest_split
#print axioms central_is_mediant
#print axioms split_margins
end MinkowskiSeparation.MixedGrowth

