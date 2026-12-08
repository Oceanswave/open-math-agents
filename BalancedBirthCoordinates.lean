import SevenDigitGapCriterion
import RealFareyConjugacy
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set MixedGrowth

def leftWeight (n i : ℕ) : ℤ:=(2:ℤ)^(n+1)*(vertex n (i+1)).1-(2*(i:ℤ)+1)*(vertex n (i+1)).2
def rightWeight (n i : ℕ) : ℤ:=(2*(i:ℤ)+1)*(vertex n i).2-(2:ℤ)^(n+1)*(vertex n i).1

theorem balance_equivalence (k M a b c d J : ℤ) (qpos : 0<b+d) (unit : b*c=a*d+1) :
    let q:=b+d
    let E:=J*q-M*(a+c)
    let U:=M*c-J*d
    let V:=J*b-M*a
    (-M<(b+k*q)*E ∧ (d+k*q)*E<M) ↔ (k*U<(k+1)*V ∧ k*V<(k+1)*U) := by
  dsimp only
  let U:=M*c-J*d
  let V:=J*b-M*a
  let E:=J*(b+d)-M*(a+c)
  have e:E=V-U:=by dsimp [E,U,V];ring
  have total:b*U+d*V=M:=by dsimp [U,V];linear_combination M*unit
  have l:M+(b+k*(b+d))*E=(b+d)*((k+1)*V-k*U):=by rw [←total,e];ring
  have r:M-(d+k*(b+d))*E=(b+d)*((k+1)*U-k*V):=by rw [←total,e];ring
  change (-M<(b+k*(b+d))*E ∧ (d+k*(b+d))*E<M) ↔ (k*U<(k+1)*V ∧ k*V<(k+1)*U)
  constructor
  · rintro ⟨x,y⟩
    have lpos:0<(b+d)*((k+1)*V-k*U):=by rw [←l];omega
    have rpos:0<(b+d)*((k+1)*U-k*V):=by rw [←r];omega
    exact ⟨sub_pos.mp (pos_of_mul_pos_right lpos qpos.le),sub_pos.mp (pos_of_mul_pos_right rpos qpos.le)⟩
  · rintro ⟨x,y⟩
    have lpos:=mul_pos qpos (sub_pos.mpr x)
    have rpos:=mul_pos qpos (sub_pos.mpr y)
    rw [←l] at lpos;rw [←r] at rpos;omega

theorem balanced_step {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {n i : ℕ} (fit : i<2^n) (k : ℕ) :
    let y:=((2*i+1:ℕ):ℝ)/(2:ℝ)^(n+1)
    |f y-y|<1/(2:ℝ)^(n+1+k) ↔
      (k:ℤ)*leftWeight n i<(k+1:ℤ)*rightWeight n i ∧
      (k:ℤ)*rightWeight n i<(k+1:ℤ)*leftWeight n i := by
  have full:2*i+1<2^(n+1):=by rw [pow_succ];omega
  have s:=signed_dyadic_gap_at hf (n:=n+1) (i:=2*i) full k
  simp only [Nat.cast_pow,Nat.cast_ofNat] at s
  dsimp only
  apply s.trans
  have det:=oriented n i fit
  let a:=(vertex n i).1
  let b:=(vertex n i).2
  let c:=(vertex n (i+1)).1
  let d:=(vertex n (i+1)).2
  have bp:0 < (b:ℤ):=by exact_mod_cast positive n i
  have unit:(b:ℤ)*c=a*d+1:=by exact_mod_cast det
  unfold fanResidual den leftWeight rightWeight
  rw [even_vertex,odd_vertex,show 2*i+2=2*(i+1) by omega,even_vertex]
  simp only [add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  exact balance_equivalence k ((2:ℤ)^(n+1)) a b c d (2*(i:ℤ)+1) (by positivity) unit

#print axioms balance_equivalence
#print axioms balanced_step
end MinkowskiSeparation.Stern

