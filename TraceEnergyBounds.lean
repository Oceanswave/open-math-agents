import TraceStageEnergies
namespace MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy
open TraceBracket
noncomputable section

theorem initial_energy:1<energy 1 5 ∧ 1/2<energy 1 6 ∧ energy 1 6<1:=by
  obtain ⟨h6,h7,_⟩:=Christoffel.initial_traces
  change christoffelTrace 1 5=6 at h6
  change christoffelTrace 1 6=7 at h7
  unfold energy wordRoot perron;rw [h6,h7];norm_num
  all_goals have u:=Real.sq_sqrt (by norm_num : (0:ℝ)≤32)
  all_goals have v:=Real.sq_sqrt (by norm_num : (0:ℝ)≤45)
  all_goals have up:=Real.sqrt_nonneg (32:ℝ)
  all_goals have vp:=Real.sqrt_nonneg (45:ℝ)
  have r:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤25) (by norm_num : (25:ℝ)<32)
  norm_num at r
  refine ⟨?_,?_,?_⟩
  · apply (lt_div_iff₀ (by norm_num : 0<(32:ℝ))).mpr
    linear_combination (norm := ring_nf) (1/4)*u+3*r <;> linarith only [u]
  · nlinarith only [v,vp]
  · have s:=Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤45) (by norm_num : (45:ℝ)<49)
    norm_num at s
    nlinarith only [v,s]

theorem energy_growth {v:TraceBracket} (ref:Refinement v.a v.m v.b v.n):
    energy v.a v.m*energy v.b v.n<energy v.numerator v.length:=by
  have eq:=stage_product_growth ref
  have p:0≤wordRoot v.a v.m:=by
    have hx:(4:ℝ)≤(christoffelTrace v.a v.m:ℝ):=by exact_mod_cast ref.invariants.x4
    exact (by linarith only [(perron_trace hx).1] : 0≤perron (christoffelTrace v.a v.m))
  have q:0≤wordRoot v.b v.n:=by
    have hy:(4:ℝ)≤(christoffelTrace v.b v.n:ℝ):=by exact_mod_cast ref.invariants.y4
    exact (by linarith only [(perron_trace hy).1] : 0≤perron (christoffelTrace v.b v.n))
  have strict:=pow_lt_pow_left₀ eq.1 (mul_nonneg p q) (by decide : (2:ℕ)≠0)
  unfold energy
  rw [div_mul_div_comm,←mul_pow,TraceBracket.length,pow_add]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr strict

theorem selected_energies (i:ℕ):
    let v:=stage i
    1<energy v.a v.m ∧ 1/2<energy v.b v.n ∧ energy v.b v.n<1:=by
  induction i with
  | zero=>exact initial_energy
  | succ i ih=>
    let v:=stage i
    change 1<energy v.a v.m ∧ 1/2<energy v.b v.n ∧ energy v.b v.n<1 at ih
    change 1<energy v.next.a v.next.m ∧ 1/2<energy v.next.b v.next.n ∧ energy v.next.b v.next.n<1
    have s:=next_energy_sign (stage_refines i)
    have grow:=energy_growth (stage_refines i)
    change (if v.contracting then energy v.numerator v.length<1 else 1<energy v.numerator v.length) at s
    by_cases h:v.contracting=true
    · rw [if_pos h] at s
      simp only [next,h,if_true]
      have pos:0<energy v.b v.n:=by linarith only [ih.2.1]
      have inc:=mul_lt_mul_of_pos_right ih.1 pos
      change energy v.a v.m*energy v.b v.n<energy v.numerator v.length at grow
      exact ⟨ih.1,by linarith only [ih.2.1,inc,grow],s⟩
    · rw [if_neg h] at s
      simp only [next,h]
      exact ⟨s,ih.2⟩

def correction (v:TraceBracket):ℝ:=Real.log (wordRoot v.numerator v.length/(wordRoot v.a v.m*wordRoot v.b v.n))

theorem small_correction (i:ℕ):
    0<correction (stage i) ∧ correction (stage i)<6/(2:ℝ)^(stage i).length:=by
  let v:=stage i
  obtain ⟨_,pos,up⟩:=stage_product_growth (stage_refines i)
  obtain ⟨a,b,_⟩:=selected_energies i
  change 1<energy v.a v.m at a
  change 1/2<energy v.b v.n at b
  have prod:1/2<energy v.a v.m*energy v.b v.n:=by
    have k:=mul_lt_mul_of_pos_right a (by linarith only [b] : 0<energy v.b v.n)
    linarith only [b,k]
  unfold energy at prod;rw [div_mul_div_comm,←mul_pow,←pow_add] at prod
  let K:=wordRoot v.a v.m*wordRoot v.b v.n
  change 1/2<K^2/(2:ℝ)^v.length at prod
  have powpos:0<(2:ℝ)^v.length:=by positivity
  have lb:=(lt_div_iff₀ powpos).mp prod
  have kp:0<K^2:=by linarith only [lb,powpos]
  refine ⟨pos,lt_trans up ?_⟩
  change 3/K^2<6/(2:ℝ)^v.length
  apply (div_lt_div_iff₀ kp powpos).mpr
  linarith only [lb]

#print axioms selected_energies
#print axioms small_correction
end
end MinkowskiSeparation.MixedGrowth.Chords.Rotation.Rauzy

