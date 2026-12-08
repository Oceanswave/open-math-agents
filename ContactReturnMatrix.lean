import FixedContactParameters
open private MinkowskiSeparation.Jump.composition from RationalJumpWord
namespace MinkowskiSeparation.MixedGrowth.Chords
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh Jump

def digitsMatrix (s:ℕ→Bool) (m:ℕ):ℕ→Word
  | 0=>Jump.unit
  | t+1=>(digitsMatrix s m t).merge (if s (m+t) then rbit else lbit)

theorem matrix_fits {x:ℝ} (xp:0 ≤ x) (m n:ℕ):
    (digitsMatrix (bit x) m n).act (mesh m (address x m))=mesh (m+n) (address x (m+n)):=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit,Word.act]
  | succ n ih=>
    rw [digitsMatrix,MinkowskiSeparation.Jump.composition,ih,←Nat.add_assoc,address_succ xp (m+n)]
    cases h:bit x (m+n)
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero,mesh_left]
      simp [Word.act,lbit,Box.left,Nat.mul_comm 2]
    · simp only [if_true,mesh_right]
      simp [Word.act,rbit,Box.right,Nat.mul_comm 2]

theorem matrix_scale (s:ℕ→Bool) (m n:ℕ):
    0 < (digitsMatrix s m n).a ∧ (digitsMatrix s m n).m=2^n:=by
  induction n with
  | zero=>simp [digitsMatrix,Jump.unit]
  | succ n ih=>
    rw [digitsMatrix];cases h:s (m+n) <;> simp [Word.merge,lbit,rbit,ih.2,pow_succ] <;> omega

noncomputable def factor (w:Word) (u:ℝ):ℝ:=w.a+w.c*u
noncomputable def numer (w:Word) (u:ℝ):ℝ:=w.b+w.d*u

theorem param_transport {s:Box} {w:Word} {x u:ℝ} (u0:0 ≤ u) (bp:0 < (w.act s).b)
    (interior:0 < (s.c:ℝ)-s.d*x) (hit:ray (w.act s) u=x):
    factor w u*param s x=numer w u:=by
  have den:0 < ((w.act s).b:ℝ)*1+(w.act s).d*u:=by positivity
  have id:=(div_eq_iff den.ne').mp hit
  dsimp only [Word.act] at id
  push_cast at id
  unfold param factor numer
  rw [←mul_div_assoc]
  apply (div_eq_iff interior.ne').mpr
  linarith only [id]

theorem weight_transport {s:Box} {w:Word} {z u:ℝ} (id:factor w u*z=numer w u):
    weight (w.act s) u=weight s z*factor w u:=by
  dsimp [weight,Word.act,factor,numer] at *
  push_cast
  linear_combination -(s.d:ℝ)*id

theorem return_sign {F:ℝ→ℝ} {s:Box} {w:Word} {u z:ℝ}
    (zp:0 ≤ z) (up:0 ≤ u) (den:0 < weight s z) (e:0 < factor w u) (scale:0 < s.m)
    (id:factor w u*z=numer w u) (left_:Supports F z (slope s z)) (right_:Supports F u (slope (w.act s) u)):
    0 ≤ (factor w u*u-numer w u)*((factor w u)^2-w.m):=by
  have t:=weight_transport (s:=s) id
  have mp:0 < (s.m:ℝ):=by exact_mod_cast scale
  have relation:slope (w.act s) u*(factor w u)^2=slope s z*w.m:=by
    unfold slope
    rw [t,mul_pow];change (((s.m*w.m:ℕ):ℝ)/_)*_=_
    rw [Nat.cast_mul];field_simp [den.ne',e.ne']
  have sp:0 < slope s z:=div_pos mp (sq_pos_of_pos den)
  have v:factor w u*u-numer w u=factor w u*(u-z):=by rw [←id];ring
  rw [v]
  rcases lt_trichotomy z u with lt|eq|gt
  · have ord:=support_order zp up lt left_ right_
    have cmp:=mul_le_mul_of_nonneg_right ord (sq_nonneg (factor w u))
    rw [relation] at cmp
    exact mul_nonneg (mul_nonneg e.le (sub_nonneg.mpr lt.le)) (sub_nonneg.mpr ((mul_le_mul_iff_right₀ sp).mp cmp))
  · simp [eq]
  · have ord:=support_order up zp gt right_ left_
    have cmp:=mul_le_mul_of_nonneg_right ord (sq_nonneg (factor w u))
    rw [relation] at cmp
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos e.le (sub_nonpos.mpr gt.le))
      (sub_nonpos.mpr ((mul_le_mul_iff_right₀ sp).mp cmp))

#print axioms matrix_fits
#print axioms param_transport
#print axioms return_sign
end MinkowskiSeparation.MixedGrowth.Chords
