import SingleBirthFanTest
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh MinkowskiSeparation.Bisection.Fourfold

def neighborAt (h:ℕ) (side:Bool) (t:ℕ):ℕ:=
  let J:=2^t*anchor h
  if side then J+1 else J-1
noncomputable def neighborDisp (b h:ℕ) (side:Bool) (t:ℕ):ℝ:=
  let x:=disp (level b+t) (neighborAt h side t)
  if side then x else -x

theorem fan_in_seed {b h:ℕ} (w:inner b h) (s:Bool) (t:ℕ):
    13*2^(b+1+t)≤neighborAt h s t ∧ neighborAt h s t≤14*2^(b+1+t) := by
  have lo:=Nat.mul_lt_mul_of_pos_left w.1 (Nat.two_pow_pos t)
  have hi:=Nat.mul_lt_mul_of_pos_left w.2 (Nat.two_pow_pos t)
  rw [pow_add 2 (b+1) t]
  have id (k:ℕ): k*(2^(b+1)*2^t)=2^t*(k*2^(b+1)):=by ring
  rw [id,id]
  cases s <;> simp only [neighborAt,anchor,Bool.false_eq_true,if_false,if_true] <;> omega

theorem neighbor_sign {b h:ℕ} (win:inner b h) (s:Bool) (t:ℕ):
    neighborDisp b h s t=signedDisp b h s-gap (qden b h) (dden b h s) (2^level b) t := by
  obtain ⟨_,l,r⟩:=values (i:=2*h) (inner_fit win) t
  cases s
  · change -disp (level b+t) (2^t*(2*h+1)-1)= -disp (level b) (2*h+1)-_
    rw [l];unfold qden dden anchor neighbor;simp only [Bool.false_eq_true,if_false];ring
  · exact r

theorem neighbor_denom {b h:ℕ} (_:inner b h) (s:Bool) (t:ℕ):
    den (level b+t) (neighborAt h s t)=dden b h s+t*qden b h := by
  obtain ⟨l,_,r⟩:=fan_vertices (level b) (2*h) t
  cases s
  · exact congrArg Prod.snd l
  · exact congrArg Prod.snd r

theorem den_split (b h:ℕ) (s:Bool):dden b h s+dden b h (!s)=qden b h := by
  have e:den (level b) (2*h+2)=den (5+b) (h+1):=by
    rw [show 2*h+2=2*(h+1) by omega];exact den_even ..
  have l:den (level b) (2*h)=den (5+b) h:=den_even ..
  have q:qden b h=den (5+b) h+den (5+b) (h+1):=den_mid ..
  cases s
  · change den (level b) (2*h)+den (level b) (2*h+2)=qden b h
    rw [e,l,q]
  · change den (level b) (2*h+2)+den (level b) (2*h)=qden b h
    rw [e,l,q,Nat.add_comm]

noncomputable def θ (b h:ℕ) (s:Bool):ℝ:=(dden b h s:ℝ)/(qden b h:ℝ)
noncomputable def z (b h:ℕ) (s:Bool):ℝ:=(qden b h:ℝ)^2*signedDisp b h s
noncomputable def mass (b h:ℕ):ℝ:=(qden b h:ℝ)^2/(2:ℝ)^level b

theorem complementary (b h:ℕ) (s:Bool):θ b h (!s)=1-θ b h s ∧ z b h (!s)= -z b h s := by
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have e:(dden b h s:ℝ)+dden b h (!s)=qden b h:=by exact_mod_cast den_split b h s
  constructor
  · unfold θ;field_simp [qp.ne'];linarith only [e]
  · cases s <;> simp [z,signedDisp]

theorem theta_bounds (b h:ℕ) (s:Bool):0<θ b h s ∧ θ b h s<1:=by
  have dp:0<(dden b h s:ℝ):=by exact_mod_cast positive (level b) (neighbor h s)
  have ep:0<(dden b h (!s):ℝ):=by exact_mod_cast positive (level b) (neighbor h (!s))
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  have e:(dden b h s:ℝ)+dden b h (!s)=qden b h:=by exact_mod_cast den_split b h s
  unfold θ;exact ⟨div_pos dp qp,(div_lt_one qp).mpr (by linarith)⟩

theorem mass_pos (b h:ℕ):0 < mass b h:=by
  have qp:0<(qden b h:ℝ):=by exact_mod_cast positive (level b) (anchor h)
  unfold mass;positivity

theorem scaled {b h:ℕ} (win:inner b h) (s:Bool) (t:ℕ) :
    (den (level b+t) (neighborAt h s t):ℝ)^2 * neighborDisp b h s t =
      (θ b h s+t)^2*(z b h s+mass b h/2^t-1/(θ b h s+t)) := by
  rw [neighbor_denom win s t,neighbor_sign win s t]
  let q:ℝ:=qden b h;let d:ℝ:=dden b h s
  have qp:0<q:=by dsimp[q];exact_mod_cast positive (level b) (anchor h)
  have dp:0<d:=by dsimp[d];exact_mod_cast positive (level b) (neighbor h s)
  have denp:0<d+t*q:=by positivity
  unfold gap θ z mass
  push_cast
  change (d+t*q)^2*(signedDisp b h s-(1/(q*(d+t*q))-1/(2^level b*2^t)))=
    (d/q+t)^2*(q^2*signedDisp b h s+q^2/2^level b/2^t-1/(d/q+t))
  have e:d/q+t=(d+t*q)/q:=by field_simp
  rw [e]
  field_simp [qp.ne',denp.ne'];ring

#print axioms scaled
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

