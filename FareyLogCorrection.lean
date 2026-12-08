import AllLengthContactBalance
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open MinkowskiSeparation.ReturnGap
noncomputable section

def perron (t:ℝ):ℝ:=(t+Real.sqrt (t^2-4))/2
def logRate (t:ℝ) (L:ℕ):ℝ:=Real.log (perron t)-(L:ℝ)*Real.log 2/2

theorem perron_trace {t:ℝ} (big:4≤t):3≤perron t ∧ t=perron t+1/perron t:=by
  have arg:0≤t^2-4:=by nlinarith only [sq_nonneg (t-4),big]
  have rt:=Real.sq_sqrt arg
  have nn:=Real.sqrt_nonneg (t^2-4)
  have rise:2≤Real.sqrt (t^2-4):=by nlinarith only [rt,nn,sq_nonneg (t-4),big]
  have large:3≤perron t:=by dsimp [perron];linarith only [big,rise]
  have pos:0<perron t:=by linarith
  refine ⟨large,?_⟩
  apply mul_right_cancel₀ pos.ne' (b:=perron t)
  rw [add_mul,one_div_mul_cancel pos.ne']
  dsimp [perron];nlinarith only [rt]

theorem trace_sheet_increasing {a b:ℝ} (ap:1≤a) (bp:1≤b) (le_:a≤b):a+1/a≤b+1/b:=by
  have ab:1≤a*b:=one_le_mul_of_one_le_of_one_le ap bp
  have factor:=mul_nonneg (sub_nonneg.mpr le_) (sub_nonneg.mpr ab)
  have pos:0<a*b:=by linarith
  apply (mul_le_mul_iff_left₀ pos).mp
  have an:a≠0:=by linarith
  have bn:b≠0:=by linarith
  field_simp [an,bn] at *
  nlinarith only [factor]

theorem mixed_log_correction {A B E:ℝ} (a:3≤A) (b:3≤B) (e:3≤E)
    (large:max A B≤E+1/E) (fr:(A+1/A)^2+(B+1/B)^2+(E+1/E)^2-(A+1/A)*(B+1/B)*(E+1/E)=5):
    A*B<E ∧ 0<Real.log (E/(A*B)) ∧ Real.log (E/(A*B))<3/(A*B)^2:=by
  let K:=A*B
  have kp:0<K:=mul_pos (by linarith) (by linarith)
  have k1:1≤K:=one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have ep:0<E:=by linarith
  obtain ⟨hp,id⟩:=fricke_twist a b large fr
  obtain ⟨_,_,cap⟩:=four_rates a b hp id
  change (K+1/K+(E+1/E-K-1/K))^2<K^2+8 at cap
  rw [show K+1/K+(E+1/E-K-1/K)=E+1/E by ring] at cap
  have ke:K<E:=by
    by_contra! rev
    have order:=trace_sheet_increasing (by linarith : 1≤E) k1 rev
    change 0<E+1/E-K-1/K at hp
    linarith only [order,hp]
  have ed:E*(1/E)=1:=by field_simp
  have sq:E^2<K^2+6:=by nlinarith only [cap,ed,sq_nonneg (1/E)]
  have qp:0<E/K:=div_pos ep kp
  have logineq:=Real.log_le_sub_one_of_pos (pow_pos qp 2)
  rw [Real.log_pow,div_pow] at logineq
  have ub:E^2/K^2<1+6/K^2:=by
    calc E^2/K^2 < (K^2+6)/K^2:=(div_lt_div_iff_of_pos_right (pow_pos kp 2)).mpr sq
         _ = 1+6/K^2:=by rw [add_div,div_self (pow_ne_zero 2 kp.ne')]
  change A*B<E ∧ 0<Real.log (E/K) ∧ Real.log (E/K)<3/K^2
  refine ⟨ke,Real.log_pos ((one_lt_div kp).mpr ke),?_⟩
  norm_num only [Nat.cast_ofNat] at logineq
  rw [show 6/K^2=2*(3/K^2) by ring] at ub
  linarith only [logineq,ub]

#print axioms perron_trace
#print axioms mixed_log_correction
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

