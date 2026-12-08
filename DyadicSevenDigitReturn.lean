import EighthRationalWitness
import RationalOrbitAmplification
import MeshFanFlatness
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

theorem image_inside_seed {p q : ℕ} {y : ℝ} (large : 2 ≤ q)
    (win : (p:ℝ)/q∈Ioo (5/12:ℝ) (3/7)) (gap : 8*(q:ℝ)^2*|y-(p:ℝ)/q| < 1) :
    y∈Ioo (5/12:ℝ) (3/7) := by
  have qr:0 < (q:ℝ):=by exact_mod_cast (by omega : 0 < q)
  have Q:(2:ℝ) ≤ q:=by exact_mod_cast large
  have left:5*q < 12*p:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ (by norm_num : (0:ℝ) < 12) qr).mp win.1] : (5:ℝ)*q < 12*p)
  have right:7*p < 3*q:=by exact_mod_cast (by linarith only [(div_lt_div_iff₀ qr (by norm_num : (0:ℝ) < 7)).mp win.2] : (7:ℝ)*p < 3*q)
  have L:(5:ℝ)*q+1 ≤ 12*p:=by exact_mod_cast (by omega : 5*q+1 ≤ 12*p)
  have R:(7:ℝ)*p+1 ≤ 3*q:=by exact_mod_cast (by omega : 7*p+1 ≤ 3*q)
  have near:|y-(p:ℝ)/q| < 1/(12*q):=by
    have first:|y-(p:ℝ)/q| < 1/(8*(q:ℝ)^2):=(lt_div_iff₀ (by positivity)).mpr (by linarith only [gap])
    apply first.trans_le
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right Q qr.le,qr.le]
  have err:=abs_lt.mp near
  have e:(p:ℝ)/q*q=p:=div_mul_cancel₀ _ qr.ne'
  have e':1/(12*(q:ℝ))*(12*q)=1:=div_mul_cancel₀ _ (by positivity)
  have vl:=mul_lt_mul_of_pos_right err.1 (show 0 < 12*(q:ℝ) by positivity)
  have vr:=mul_lt_mul_of_pos_right err.2 (show 0 < 12*(q:ℝ) by positivity)
  constructor
  · apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 12)).mpr
    apply (mul_lt_mul_iff_left₀ qr).mp
    nlinarith only [vl,L,e,e']
  · apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 7)).mpr
    apply (mul_lt_mul_iff_left₀ qr).mp
    nlinarith only [vr,R,e,e']

theorem eighth_returns_seven {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {p q : ℕ}
    (pp : 0 < p) (pq : p < q) (cop : p.Coprime q) (win : (p:ℝ)/q ∈ Ioo (5/12:ℝ) (3/7))
    (small : 8*(q:ℝ)^2*|f ((p:ℝ)/q)-(p:ℝ)/q| < 1) :
    ∃ j N : ℕ,j%2=1 ∧ 8*q < 2^N ∧ (j:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7) ∧
      f ((p:ℝ)/q)=(j:ℝ)/2^N ∧ |f ((j:ℝ)/2^N)-(j:ℝ)/2^N| < 1/(2:ℝ)^(N+7) := by
  obtain ⟨n,k,sz,birth,de⟩:=reduced_birth pp pq cop
  obtain ⟨room,ld,rd⟩:=birth_neighbors sz de
  let N:=n+1
  let j:=2*k+1
  let x:ℝ:=(p:ℝ)/q
  let y:ℝ:=(j:ℝ)/2^N
  have qr:0 < (q:ℝ):=by exact_mod_cast pp.trans pq
  have fit:j < 2^N:=by dsimp only [j,N];rw [pow_succ];omega
  have atX:point N j=x:=birth
  have value:f x=y:=atX ▸ (mesh_value hf fit.le).2
  have wy:y∈Ioo (5/12:ℝ) (3/7):=value ▸ image_inside_seed (by omega) win small
  have unit:y∈Icc (0:ℝ) 1:=⟨by linarith [wy.1],by linarith [wy.2]⟩
  have close:|y-point N j|<1/((q:ℝ)^2*((7:ℕ)+1:ℝ)):=by
    rw [atX,←value]
    apply (lt_div_iff₀ (by positivity)).mpr
    change 8*(q:ℝ)^2*|f x-x|<1 at small
    push_cast
    linarith only [small]
  have sharp:=strict_flat_near_vertex hf room de ld rd unit 7 close
  change (2:ℝ)^(N+7)*|f y-f (point N j)|<1 at sharp
  rw [atX,value] at sharp
  have off:f x≠x:=by
    intro same
    have irr:=Orbit.left_irrational hf (show x∈Ioo (0:ℝ) (1/2) from ⟨by linarith [win.1],by linarith [win.2]⟩) same
    exact irr ⟨(p:ℚ)/q,by push_cast;rfl⟩
  have lattice:=displaced_vertex hf fit.le (show f (point N j)≠point N j by rwa [atX])
  change 1 ≤ (2^N*(den N j:ℝ))*|f (point N j)-point N j| at lattice
  rw [atX,de] at lattice
  have nd:0 < |f x-x|:=abs_pos.mpr (sub_ne_zero.mpr off)
  have big:8*(q:ℝ) < 2^N:=by
    apply (mul_lt_mul_iff_left₀ (mul_pos qr nd)).mp
    change 8*(q:ℝ)^2*|f x-x|<1 at small
    linarith only [small,lattice]
  refine ⟨j,N,by dsimp[j];omega,by exact_mod_cast big,wy,value,?_⟩
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith only [sharp])

theorem shift_three (s : ℕ) : 2^(s+3)=8*2^s := by rw [pow_add];ring

theorem reversal_needs_dyadic_return {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (rev : reversedRow) :
    ∃ j N : ℕ,j%2=1 ∧ 5716236 < N ∧ (j:ℝ)/2^N∈Ioo (5/12:ℝ) (3/7) ∧
      |f ((j:ℝ)/2^N)-(j:ℝ)/2^N| < 1/(2:ℝ)^(N+7) := by
  obtain ⟨p,q,large,cop,win,small⟩:=small_rational_large hf rev
  have pos:0 < q:=(Nat.two_pow_pos 5716233).trans large
  have qr:0 < (q:ℝ):=by exact_mod_cast pos
  have pp:0 < p:=by exact_mod_cast (div_pos_iff_of_pos_right qr).mp ((by norm_num : (0:ℝ)<5/12).trans win.1)
  have pq:p < q:=by exact_mod_cast (div_lt_one qr).mp (win.2.trans (by norm_num))
  obtain ⟨j,N,odd,big,mem,_,good⟩:=eighth_returns_seven hf pp pq cop win small
  refine ⟨j,N,odd,?_,mem,good⟩
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc 2^5716236=8*2^5716233:=shift_three 5716233
       _ < 8*q:=Nat.mul_lt_mul_of_pos_left large (by decide)
       _ < 2^N:=big

#print axioms eighth_returns_seven
#print axioms reversal_needs_dyadic_return
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

