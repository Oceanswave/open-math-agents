import RealFareyConjugacy
import DeepPrimitiveTail
namespace MinkowskiSeparation.Strong.Deep
open OMA.S_oeis_a048820 Set
noncomputable def blend (a c t:ℝ) := a*(1-t)+c*t
noncomputable def slopeTarget (t:ℝ) := blend alpha gamma t / blend terminal.b terminal.d t
noncomputable def original (t:ℝ) := Chart.frac terminal (1-t) t

private theorem data :
    alpha+terminal.j*terminal.b=terminal.m*terminal.a ∧
    gamma+terminal.j*terminal.d=terminal.m*terminal.c ∧
    0 < min terminal.b terminal.d ∧ 2^286566*terminal.m<(min terminal.b terminal.d)^2 ∧
    alpha<terminal.b ∧ gamma<terminal.d ∧ 0<alpha ∧ 0<terminal.m := by decide +kernel

private theorem blend_floor {b d k t:ℝ} (kb:k≤b) (kd:k≤d) (ht:t∈Icc (0:ℝ) 1) :
    k≤blend b d t:=by
  unfold blend
  nlinarith only [mul_le_mul_of_nonneg_right kb (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_right kd ht.1]

private theorem lowerDen {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    ((min terminal.b terminal.d:ℕ):ℝ)≤blend terminal.b terminal.d t :=
  blend_floor (by exact_mod_cast min_le_left terminal.b terminal.d) (by exact_mod_cast min_le_right terminal.b terminal.d) ht

private theorem positiveDen {t:ℝ} (ht:t∈Icc (0:ℝ) 1) : 0<blend terminal.b terminal.d t :=
  (show (0:ℝ)<(min terminal.b terminal.d:ℕ) by exact_mod_cast data.2.2.1).trans_le (lowerDen ht)

private theorem cross' {a b c d m x y:ℝ} (det:b*c=d*a+m) :
    blend a c y*blend b d x-blend a c x*blend b d y=(y-x)*m:=by
  unfold blend
  linear_combination (y-x)*det

theorem target_secant {x y:ℝ} (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) :
    slopeTarget y-slopeTarget x=(y-x)*terminal.m/(blend terminal.b terminal.d x*blend terminal.b terminal.d y):=by
  have det : (terminal.b:ℝ)*gamma=(terminal.d:ℝ)*alpha+terminal.m:=by exact_mod_cast residual_determinant
  have cross:=cross' (x:=x) (y:=y) det
  unfold slopeTarget
  field_simp [(positiveDen hx).ne',(positiveDen hy).ne']
  linarith only [cross]

private theorem cast_margin {e m k:ℕ} (h:2^e*m<k^2) : (2:ℝ)^e*m<(k:ℝ)^2:=by exact_mod_cast h

theorem target_flat {x y:ℝ} (hx:x∈Icc (0:ℝ) 1) (hy:y∈Icc (0:ℝ) 1) (lt:x<y) :
    0<slopeTarget y-slopeTarget x ∧ slopeTarget y-slopeTarget x<(y-x)/(2:ℝ)^286566 := by
  rw [target_secant hx hy]
  have bpos:=positiveDen hx
  have dpos:=positiveDen hy
  have mpos : 0<(terminal.m:ℝ):=by exact_mod_cast data.2.2.2.2.2.2.2
  have lo:=lowerDen hx
  have hi:=lowerDen hy
  let k:ℝ:=((min terminal.b terminal.d:ℕ):ℝ)
  have kp:0≤k:=Nat.cast_nonneg _
  have good : (2:ℝ)^286566*terminal.m<k^2:=cast_margin data.2.2.2.1
  have prod : k*k≤blend terminal.b terminal.d x*blend terminal.b terminal.d y:=mul_le_mul lo hi kp bpos.le
  have bound : (2:ℝ)^286566*terminal.m<blend terminal.b terminal.d x*blend terminal.b terminal.d y:=lt_of_lt_of_le (by simpa only [pow_two] using good) prod
  refine ⟨div_pos (mul_pos (sub_pos.mpr lt) mpos) (mul_pos bpos dpos),?_⟩
  apply (div_lt_div_iff₀ (mul_pos bpos dpos) (by positivity)).mpr
  simpa only [mul_left_comm,mul_assoc,mul_comm] using mul_lt_mul_of_pos_left bound (sub_pos.mpr lt)

private theorem shift_chart {a b c d j m l r t:ℝ} (den:blend b d t≠0)
    (L:l+j*b=m*a) (R:r+j*d=m*c) :
    m*(blend a c t/blend b d t)-j=blend l r t/blend b d t:=by
  field_simp [den]
  unfold blend
  linear_combination -(1-t)*L-t*R

theorem fixed_iff {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    f (original t)=original t ↔ f t=slopeTarget t:=by
  have law:=Chart.reach_conjugacy Jump.capture2000005.1 f hf (1-t) t (sub_nonneg.mpr ht.2) ht.1 (by linarith)
  rw [show 1-t+t=1 by ring,div_one] at law
  change (terminal.m:ℝ)*f (original t)=terminal.j+f t at law
  have L : (alpha:ℝ)+terminal.j*terminal.b=terminal.m*terminal.a:=by exact_mod_cast data.1
  have R : (gamma:ℝ)+terminal.j*terminal.d=terminal.m*terminal.c:=by exact_mod_cast data.2.1
  have eq:=shift_chart (positiveDen ht).ne' L R
  change (terminal.m:ℝ)*original t-terminal.j=slopeTarget t at eq
  have pos : 0<(terminal.m:ℝ):=by exact_mod_cast data.2.2.2.2.2.2.2
  constructor
  · intro fixed;rw [fixed] at law;linarith only [law,eq]
  · intro fixed;rw [fixed] at law
    apply (mul_left_cancel₀ pos.ne')
    linarith only [eq,law]

#print axioms target_flat
#print axioms fixed_iff
end MinkowskiSeparation.Strong.Deep
