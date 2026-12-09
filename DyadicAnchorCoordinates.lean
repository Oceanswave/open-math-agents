import FirstReversalParameterBox
import SevenDigitGapCriterion
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
open MinkowskiLocalSlopes.Mesh OMA.S_oeis_a048820 Set

def residual (b h:ℕ) (s:Bool):ℤ:=if s then fanResidual (level b) (2*h) else -fanResidual (level b) (2*h)
noncomputable def ordinate (b h:ℕ):ℝ:=(anchor h:ℝ)/(2:ℝ)^level b

theorem residual_identity (b h:ℕ) (s:Bool):
    (residual b h s:ℝ)*qden b h=(2:ℝ)^level b*z b h s:=by
  let p:ℝ:=(vertex (level b) (anchor h)).1
  let q:ℝ:=qden b h
  have qp:0<q:=by dsimp [q,qden,den];exact_mod_cast positive (level b) (anchor h)
  have m:(2:ℝ)^level b≠0:=by positivity
  have hD:(fanResidual (level b) (2*h):ℝ)=(anchor h:ℝ)*q-(2:ℝ)^level b*p:=by
    simp only [fanResidual,anchor,q,qden,p,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  have dx:disp (level b) (anchor h)=(anchor h:ℝ)/(2:ℝ)^level b-p/q:=rfl
  cases s <;> simp only [residual,Bool.false_eq_true,if_true,if_false,Int.cast_neg,hD,z,signedDisp,dx]
  all_goals rw [show (qden b h:ℝ)=q from rfl]
  all_goals field_simp [qp.ne',m] <;> ring

theorem coordinate_gap {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {b h:ℕ} (win:inner b h)
    (s:Bool) (pos:0<z b h s) (t:ℕ):
    (2:ℝ)^level b*|f (ordinate b h)-ordinate b h|<1/(2:ℝ)^t ↔
      z b h s*(θ b h s+t)<1:=by
  let n:=level b;let E:=fanResidual n (2*h);let q:ℝ:=qden b h
  let d:ℝ:=dden b h s;let N:ℝ:=(2:ℝ)^n
  have Q:0<q:=by dsimp [q,qden,den];exact_mod_cast positive _ _
  have P:0<N:=by dsimp [N];positivity
  have G:=signed_dyadic_gap_at hf (inner_fit win) t
  have scale:(N*|f (ordinate b h)-ordinate b h|<1/(2:ℝ)^t) ↔ |f (ordinate b h)-ordinate b h|<1/(2:ℝ)^(n+t):=by
    rw [mul_comm N,←lt_div_iff₀ P,pow_add];dsimp [N];rw [div_div,mul_comm ((2:ℝ)^t)]
  have eq: (residual b h s:ℝ)*q=N*z b h s:=residual_identity b h s
  have ep:0<(residual b h s:ℝ):=pos_of_mul_pos_left (eq.symm ▸ mul_pos P pos) Q.le
  have test:((d+t*q)*(residual b h s:ℝ)<N) ↔ z b h s*(θ b h s+t)<1:=by
    change _ ↔ z b h s*(d/q+t)<1
    have A:z b h s=(residual b h s:ℝ)*q/N:=by apply (eq_div_iff P.ne').mpr;linarith only [eq,mul_comm N (z b h s)]
    rw [A]
    field_simp [P,Q]
  change N*|f (ordinate b h)-ordinate b h|<_ ↔ _
  rw [scale,←test]
  dsimp only at G
  have form:ordinate b h=((2*h+1:ℕ):ℝ)/(2^n:ℕ):=by simp [ordinate,anchor,n]
  rw [form,G]
  have NN:(0:ℤ)<(2:ℤ)^n:=by positivity
  cases s
  · have sign:E<0:=by exact_mod_cast (show (0:ℝ)< -(E:ℝ) by simpa only [residual,Bool.false_eq_true,if_false,Int.cast_neg] using ep) |> neg_pos.mp
    have auto:(den n (2*h+2)+(t:ℤ)*den n (2*h+1))*E < (2:ℤ)^n:=lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) sign.le) NN
    change _ ∧ _ ↔ _
    rw [and_iff_left auto]
    simp only [residual,Bool.false_eq_true,if_false,Int.cast_neg]
    change -((2:ℤ)^n)<_ ↔ ((den n (2*h):ℝ)+t*(den n (2*h+1):ℝ))*(-(E:ℝ))<(2:ℝ)^n
    push_cast
    exact_mod_cast (show -((2:ℤ)^n)<(den n (2*h)+(t:ℤ)*den n (2*h+1))*E ↔ (den n (2*h)+(t:ℤ)*den n (2*h+1))*(-E)<(2:ℤ)^n by rw [mul_neg];omega)
  · have sign:0<E:=by exact_mod_cast (show (0:ℝ)<(E:ℝ) by simpa only [residual,if_true] using ep)
    have auto:-((2:ℤ)^n)<(den n (2*h)+(t:ℤ)*den n (2*h+1))*E:=lt_of_lt_of_le (by omega) (mul_nonneg (by positivity) sign.le)
    rw [and_iff_right auto]
    change _ ↔ ((den n (2*h+2):ℝ)+t*(den n (2*h+1):ℝ))*(E:ℝ)<(2:ℝ)^n
    exact_mod_cast Iff.rfl

#print axioms residual_identity
#print axioms coordinate_gap
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
