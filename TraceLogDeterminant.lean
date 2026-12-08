import TraceEnergyBounds
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

def rate (a:ℤ) (m:ℕ):ℝ:=Real.log (energy a m)/2
def logDet (v:TraceBracket):ℝ:=(v.n:ℝ)*rate v.a v.m-(v.m:ℝ)*rate v.b v.n

theorem rate_identity {a:ℤ} {m:ℕ} (h:4≤christoffelTrace a m):
    rate a m=Real.log (wordRoot a m)-(m:ℝ)*Real.log 2/2:=by
  have h':(4:ℝ)≤(christoffelTrace a m:ℝ):=by exact_mod_cast h
  have pos:0<wordRoot a m:=by dsimp [wordRoot];linarith only [(perron_trace h').1]
  unfold rate energy
  rw [Real.log_div (pow_ne_zero 2 pos.ne') (by positivity),Real.log_pow,Real.log_pow]
  push_cast;ring

theorem mediant_rate {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v:=by
  let h:=ref.invariants
  have z:4≤christoffelTrace v.numerator v.length:=h.x4.trans ((max_le_iff.mp h.zmax).1)
  have p {a:ℤ} {m:ℕ} (big:4≤christoffelTrace a m):0<wordRoot a m:=by
    have u:(4:ℝ)≤(christoffelTrace a m:ℝ):=by exact_mod_cast big
    dsimp [wordRoot];linarith only [(perron_trace u).1]
  unfold correction
  rw [rate_identity z,rate_identity h.x4,rate_identity h.y4,Real.log_div (p z).ne' (mul_pos (p h.x4) (p h.y4)).ne',Real.log_mul (p h.x4).ne' (p h.y4).ne']
  simp only [TraceBracket.length,Nat.cast_add];ring

theorem selected_rate_signs (i:ℕ):
    0<rate (stage i).a (stage i).m ∧ rate (stage i).b (stage i).n<0:=by
  obtain ⟨a,b,c⟩:=selected_energies i
  exact ⟨div_pos (Real.log_pos a) (by norm_num),div_neg_of_neg_of_pos (Real.log_neg (by linarith only [b]) c) (by norm_num)⟩

theorem initial_determinant:5/16<logDet (stage 0):=by
  have ⟨r,_,_⟩:=initial_energy
  have pos:0<rate 1 5:=div_pos (Real.log_pos r) (by norm_num)
  have hx:christoffelTrace 1 6=7:=Christoffel.initial_traces.2.1
  have cap:energy 1 6<7/8:=by
    unfold energy wordRoot perron;rw [hx];norm_num
    have s:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤45) (by norm_num : (45:ℝ)<49)
    norm_num at s
    nlinarith only [s,Real.sq_sqrt (by norm_num : (0:ℝ)≤45)]
  have v:=initial_energy.2.1
  have up:=Real.log_le_sub_one_of_pos (by linarith only [v] : 0<energy 1 6)
  change 5/16<(6:ℝ)*rate 1 5-5*(Real.log (energy 1 6)/2)
  linarith only [pos,up,cap]

theorem determinant_step (i:ℕ):
    let v:=stage i
    |logDet v.next-logDet v|≤(v.length:ℝ)*correction v:=by
  let v:=stage i
  have add_:=mediant_rate (stage_refines i)
  change rate v.numerator v.length=rate v.a v.m+rate v.b v.n+correction v at add_
  have pos:0≤correction v:=(small_correction i).1.le
  have m:(v.m:ℝ)≤v.length:=by exact_mod_cast (Nat.le_add_right v.m v.n)
  have n:(v.n:ℝ)≤v.length:=by exact_mod_cast (Nat.le_add_left v.n v.m)
  change |logDet v.next-logDet v|≤(v.length:ℝ)*correction v
  by_cases h:v.contracting=true
  · have id:logDet v.next-logDet v= -((v.m:ℝ)*correction v):=by
      simp only [next,h,if_true,logDet];rw [add_];simp only [TraceBracket.length,Nat.cast_add];ring
    rw [id,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos)]
    exact mul_le_mul_of_nonneg_right m pos
  · have id:logDet v.next-logDet v=(v.n:ℝ)*correction v:=by
      simp only [next,h,Bool.false_eq_true,if_false,logDet];rw [add_];simp only [TraceBracket.length,Nat.cast_add];ring
    rw [id,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) pos)]
    exact mul_le_mul_of_nonneg_right n pos

#print axioms rate_identity
#print axioms mediant_rate
#print axioms initial_determinant
#print axioms determinant_step
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

