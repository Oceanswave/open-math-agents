import BinaryRationalShadow
namespace MinkowskiSeparation.MixedGrowth
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set Bisection Chords Chords.BirthFan

def inhabits (M i q:ℕ):Prop:=0 < q ∧ i*q≤M*((i+1)*q/M)
instance (M i q:ℕ):Decidable (inhabits M i q):=by unfold inhabits;infer_instance

theorem inhabits_iff {M i q:ℕ} (mp:0 < M):inhabits M i q ↔ 0 < q ∧ ∃p:ℕ,i*q≤M*p ∧ M*p≤(i+1)*q:=by
  constructor
  · rintro ⟨qp,lo⟩
    exact ⟨qp,_,lo,by simpa only [Nat.mul_comm M] using Nat.div_mul_le_self ((i+1)*q) M⟩
  · rintro ⟨qp,p,lo,hi⟩
    exact ⟨qp,lo.trans (Nat.mul_le_mul_left M ((Nat.le_div_iff_mul_le mp).mpr (by simpa only [Nat.mul_comm p M] using hi)))⟩
private theorem nonempty_den {M:ℕ} (mp:0 < M) (i:ℕ):∃q:ℕ,inhabits M i q:=
  ⟨M,(inhabits_iff mp).mpr ⟨mp,i,by rw [Nat.mul_comm],by nlinarith only [Nat.zero_le M]⟩⟩

def leastCellDen (N i:ℕ):ℕ:=Nat.find (nonempty_den (Nat.two_pow_pos N) i)
theorem least_den_iff {N i q:ℕ}:leastCellDen N i=q ↔ inhabits (2^N) i q ∧
    ∀w:ℕ,inhabits (2^N) i w → q≤w:=by
  constructor
  · rintro rfl
    exact ⟨Nat.find_spec _,fun _ ok=>Nat.find_min' _ ok⟩
  · rintro ⟨ok,all⟩
    exact Nat.le_antisymm (Nat.find_min' _ ok) (all _ (Nat.find_spec _))

theorem mediant_reaches_cell {M i a b c d:ℕ} (mp:0 < M) (bp:0 < b) (dp:0 < d)
    (det:b*c=a*d+1) (left:M*a < i*b) (right:(i+1)*d < M*c):
    ∃A B C D:ℕ,B*C=A*D+1 ∧ M*A < i*B ∧ (i+1)*D < M*C ∧
      i*(B+D)≤M*(A+C) ∧ M*(A+C)≤(i+1)*(B+D):=by
  have height:b+d≤M:=mediant_floor det (by nlinarith only [left] : a*M < b*i) (by nlinarith only [right,dp] : i*d < c*M)
  by_cases l:M*(a+c) < i*(b+d)
  · have det':(b+d)*c=(a+c)*d+1:=by nlinarith only [det]
    exact mediant_reaches_cell mp (by positivity) dp det' l right
  by_cases r:(i+1)*(b+d) < M*(a+c)
  · have det':b*(a+c)=a*(b+d)+1:=by nlinarith only [det]
    exact mediant_reaches_cell mp bp (by positivity) det' left r
  exact ⟨a,b,c,d,det,left,right,by omega,by omega⟩
termination_by M+1-(b+d)
decreasing_by all_goals omega

theorem least_mediant_certificate {N i a b c d:ℕ} (bp:0 < b) (dp:0 < d)
    (det:b*c=a*d+1) (left:2^N*a < i*b) (right:(i+1)*d < 2^N*c)
    (lo:i*(b+d)≤2^N*(a+c)) (hi:2^N*(a+c)≤(i+1)*(b+d)):
    leastCellDen N i=b+d:=by
  apply least_den_iff.mpr
  refine ⟨(inhabits_iff (Nat.two_pow_pos N)).mpr ⟨by omega,a+c,lo,hi⟩,?_⟩
  intro w hit
  obtain ⟨wp,p,A,B⟩:=(inhabits_iff (Nat.two_pow_pos N)).mp hit
  have mp:0 < (2:ℕ)^N:=Nat.two_pow_pos N
  have l:a*w < b*p:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^N)
    nlinarith only [Nat.mul_lt_mul_of_pos_right left wp,Nat.mul_le_mul_left b A]
  have r:p*d < c*w:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^N)
    nlinarith only [Nat.mul_lt_mul_of_pos_right right wp,Nat.mul_le_mul_left d B]
  exact mediant_floor det l r

def heightAllowance (q:ℕ):ℕ:=ageFromBits (max 12 (Nat.log 2 q+1))+4

theorem minimal_shadow {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (sep:Separated x) {N:ℕ} (late:16≤N):
    let q:=leastCellDen N (address x N);2^N≤heightAllowance q*q^2:=by
  let q:=leastCellDen N (address x N)
  have hit:inhabits (2^N) (address x N) q:=(least_den_iff.mp (rfl:leastCellDen N (address x N)=q)).1
  obtain ⟨qp,p,lo,hi⟩:=(inhabits_iff (Nat.two_pow_pos N)).mp hit
  have small:q < 2^(max 12 (Nat.log 2 q+1)):=(Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  exact shadow_of_separated hf win fx sep qp late (le_max_left ..) small lo hi
#print axioms mediant_reaches_cell
#print axioms least_mediant_certificate
#print axioms minimal_shadow
end MinkowskiSeparation.MixedGrowth

