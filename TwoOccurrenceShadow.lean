import MinimumHeightAudit
namespace MinkowskiSeparation.MixedGrowth
open Set OMA.S_oeis_a048820 Bisection Chords Chords.BirthFan

theorem overlap_fraction {x:ℝ} (xp:0≤x) (u h L:ℕ)
    (eq:block (bit x) u L=block (bit x) (u+h) L):
    let K:=2^h-1;let p:=K*address x u+block (bit x) u h;let q:=2^u*K
    let j:=address x (u+h+L)
    j*q≤2^(u+h+L)*p ∧ 2^(u+h+L)*p≤(j+1)*q:=by
  let s:=bit x
  let K:=2^h-1
  have hk:2^h=K+1:=by dsimp[K];have z:=Nat.two_pow_pos h;omega
  have c:=block_append s u h L
  have d:=block_append s u L h
  rw [Nat.add_comm L h] at d
  have e:2^L*block s u h+block s u L=2^h*block s u L+block s (u+L) h:=by
    change block s u L=block s (u+h) L at eq
    omega
  have sz:block s (u+L) h≤K:=by have z:=block_lt s (u+L) h;omega
  let j:=address x (u+h+L)
  let p:=K*address x u+block s u h
  let q:=2^u*K
  have J:j=2^L*(2^h*address x u+block s u h)+block s u L:=by
    dsimp only [j,s];rw [block_address xp (u+h) L,block_address xp u h,eq]
  have val:2^(u+h+L)*p=j*q+2^u*block s (u+L) h:=by
    dsimp only [p,q];rw [J,pow_add,pow_add,hk]
    rw [hk] at e
    linear_combination (norm := ring_nf) 2^u * e
  change j*q≤2^(u+h+L)*p ∧ 2^(u+h+L)*p≤(j+1)*q
  rw [val,Nat.add_mul,one_mul]
  exact ⟨by omega,Nat.add_le_add_left (Nat.mul_le_mul_left _ sz) _⟩

theorem extremal_repeat_distance {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {x:ℝ}
    (win:x∈Ioo (5/12:ℝ) (3/7)) (fx:f x=x) (side:LeftOuter f x ∨ RightOuter f x)
    {u h L:ℕ} (hp:0<h) (big:12≤u+h) (late:16≤u+h+L)
    (eq:block (bit x) u L=block (bit x) (u+h) L):
    L≤u+h+Nat.log 2 (ageFromBits (u+h)+4):=by
  obtain ⟨lo,hi⟩:=overlap_fraction (show 0≤x by linarith [win.1]) u h L eq
  have pos:1<2^h:=Nat.one_lt_two_pow hp.ne'
  have qp:0<2^u*(2^h-1):=Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have lt:2^u*(2^h-1)<2^(u+h):=by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have z:=shadow_length lt (address_rational_shadow hf win fx side qp late big lt lo hi)
  unfold shadowBudget at z
  omega

#print axioms overlap_fraction
#print axioms extremal_repeat_distance
end MinkowskiSeparation.MixedGrowth

