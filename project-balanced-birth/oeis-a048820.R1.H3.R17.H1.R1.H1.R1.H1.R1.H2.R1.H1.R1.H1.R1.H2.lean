import OMAReductions.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
namespace BalanceIntegerProof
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

end BalanceIntegerProof
theorem OMA.solution : OMA.R_oeis_a048820_R1_H3_R17_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := BalanceIntegerProof.balance_equivalence
