import ForbiddenMatchedWord
namespace MinkowskiSeparation.Swaps.Distortion

theorem square_mod_four (t:ℕ):t^2%4≤1:=by
  have h:=Nat.pow_mod t 2 4
  have z:=Nat.mod_lt t (by decide : 0<4)
  generalize t%4=x at h z
  interval_cases x <;> norm_num at h <;> omega

theorem integer_trace_gap (t L:ℕ) (large:2≤L):
    t^2≤2^L+1 ∨ 2^L+4≤t^2:=by
  have m:4∣2^L:=pow_dvd_pow 2 large
  have z:=(Nat.dvd_iff_mod_eq_zero).mp m
  have s:=square_mod_four t
  omega

theorem eigen_square_gap {tr L:ℕ} {lam:ℝ} (big:2≤L) (lp:1<lam) (eig:lam^2+1=(tr:ℝ)*lam):
    (tr^2≤2^L+1 → lam^2+1<(2:ℝ)^L) ∧
    (2^L+4≤tr^2 → (2:ℝ)^L+1<lam^2):=by
  have sp:1<lam^2:=by nlinarith only [mul_pos (sub_pos.mpr lp) (show 0<lam+1 by linarith)]
  have square:=congrArg (fun z:ℝ=>z^2) eig
  have id:lam^2*((tr:ℝ)^2-2-lam^2)=1:=by nlinarith only [square]
  have pos:0 < (tr:ℝ)^2-2-lam^2:=(mul_pos_iff_of_pos_left (show 0<lam^2 by linarith)).mp (id ▸ zero_lt_one)
  have less:(tr:ℝ)^2-2-lam^2<1:=by
    by_contra! h
    have v:=mul_le_mul_of_nonneg_left h (sq_nonneg lam)
    nlinarith only [v,sp,id]
  constructor
  · intro le_;have long:(tr:ℝ)^2 ≤ (2:ℝ)^L+1:=by exact_mod_cast le_
    linarith only [long,pos]
  · intro le_;have long:(2:ℝ)^L+4 ≤ (tr:ℝ)^2:=by exact_mod_cast le_
    linarith only [long,less]

theorem fourth_width {a:ℝ} (big:9≤a):(1+1/a)^4 ≤ 1+5/a:=by
  have ap:0<a:=by linarith
  have id:(1+1/a)^4=((a+1)/a)^4:=by congr 1;field_simp
  rw [id,div_pow,div_le_iff₀ (pow_pos ap _)]
  have eq:(1+5/a)*a^4=a^4+5*a^3:=by field_simp
  rw [eq]
  nlinarith only [mul_nonneg (show 0≤a-7 by linarith) (sq_nonneg a),
    mul_nonneg (show 0≤a-5 by linarith) (show 0≤a+1 by linarith)]

theorem uniform_margin {tr L area:ℕ} {lam:ℝ} (big:2≤L) (lp:1<lam)
    (eig:lam^2+1=(tr:ℝ)*lam) (area9:9≤area) (wide:5*tr^2≤area):
    let H:ℝ:=(1+1/(area:ℝ))^4
    (tr^2≤2^L+1 → H*lam^2<(2:ℝ)^L) ∧
    (2^L+4≤tr^2 → H*2^L<lam^2):=by
  have ap:0<(area:ℝ):=by exact_mod_cast (show 0<area by omega)
  have small:=fourth_width (a:=area) (by exact_mod_cast area9)
  have gap:=eigen_square_gap big lp eig
  have lt:lam < (tr:ℝ):=by by_contra! bad;have h:=mul_le_mul_of_nonneg_right bad (show 0≤lam by linarith);nlinarith only [h,eig]
  have sl:lam^2<(tr:ℝ)^2:=(sq_lt_sq₀ (by linarith) (Nat.cast_nonneg _)).mpr lt
  have room:5*(tr:ℝ)^2≤area:=by exact_mod_cast wide
  have near (v:ℝ) (v0:0≤v) (vt:v≤lam^2):(1+1/(area:ℝ))^4*v<v+1:=by
    have bound:=mul_le_mul_of_nonneg_right small v0
    have d:5*v/(area:ℝ)<1:=(div_lt_one ap).mpr (by linarith only [vt,sl,room])
    rw [add_mul,one_mul,div_mul_eq_mul_div] at bound
    linarith only [d,bound]
  constructor
  · intro h;exact (near (lam^2) (sq_nonneg _) le_rfl).trans ((gap.1 h))
  · intro h;have gt:=gap.2 h
    exact (near _ (by positivity) (by linarith only [gt])).trans gt

#print axioms integer_trace_gap
#print axioms eigen_square_gap
#print axioms uniform_margin
end MinkowskiSeparation.Swaps.Distortion

