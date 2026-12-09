import FastCurveCoefficients
import FixedHornerLower
import SquarefreeCentralCuts
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset Real PowerfulEuclid.RadialLimits PowerfulEuclid.TwistSymbols PowerfulEuclid.HornerBounds

def numer (b n:ℕ):ℤ:=2*quickSymbol b n*quickCoeff n
noncomputable def damping (b:ℕ):ℝ:=Real.exp (-(Real.pi/(4*b)))
theorem damping_enclosure {b:ℕ} (bp:0<b):
    1-3.1416/(4*(b:ℝ)) ≤ damping b ∧ damping b ≤ 1/(1+3.1415/(4*(b:ℝ))):=by
  have d:0<4*(b:ℝ):=by positivity
  constructor
  · have A:=Real.add_one_le_exp (-(Real.pi/(4*b)))
    have B:=div_le_div_of_nonneg_right Real.pi_lt_d4.le d.le
    unfold damping;linarith only [A,B]
  · rw [damping,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have B:=div_le_div_of_nonneg_right Real.pi_gt_d4.le d.le
    linarith only [Real.add_one_le_exp (Real.pi/(4*b)),B]

theorem damping_tail {b:ℕ} (bp:0<b):(damping b)^(20*b)<1/3000000:=by
  have e:(3000000:ℝ)<Real.exp (15:ℝ):=by
    have E: (2.718:ℝ)^15<(Real.exp 1)^15:=pow_lt_pow_left₀ (by linarith only [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    rw [←Real.exp_nat_mul] at E
    norm_num at E
    linarith only [E]
  have P:(3000000:ℝ)<Real.exp (5*Real.pi):=e.trans (Real.exp_lt_exp.mpr (by linarith only [Real.pi_gt_three]))
  rw [damping,←Real.exp_nat_mul,show ((20*b:ℕ):ℝ)*(-(Real.pi/(4*b)))= -(5*Real.pi) by push_cast;field_simp;ring,Real.exp_neg,←one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) P

theorem poly_central (b N:ℕ):
    (2:ℂ)*∑n∈range N,centralTerm b n=(poly (fun n=>(numer b n:ℝ)/(max 1 (n:ℝ))) (damping b) 0 N:ℝ):=by
  rw [poly,Complex.ofReal_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases nz:n=0
  · simp [nz,numer,quickCoeff,centralTerm,seriesTerm]
  · have pos:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
    have E:Real.exp (-(Real.pi/(4*b))*(n:ℝ))=(damping b)^n:=by rw [mul_comm,Real.exp_nat_mul];rfl
    simp only [Nat.zero_add,max_eq_right pos,centralTerm,seriesTerm,E,coeff_eq_quick,symbol_eq,numer]
    push_cast
    ring

theorem certified_positive {b k:ℕ} [NeZero b] (eq:b=4*k+1) (sq:Squarefree b)
    {S lo hi:ℤ} (sp:0<S) (room:hi<S)
    (lower:(lo:ℝ)≤(1-3.1416/(4*(b:ℝ)))*S)
    (upper:(1/(1+3.1415/(4*(b:ℝ))))*S≤hi)
    (cert:2*S*S<horner (numer b) S lo hi 0 (20*b)*(3000000*(S-hi))):
    0<(radialValue (jacChar b)).re:=by
  let r:=damping b
  let v:=poly (fun n=>(numer b n:ℝ)/(max 1 (n:ℝ))) r 0 (20*b)
  let z:=horner (numer b) S lo hi 0 (20*b)
  have bp:0<b:=NeZero.pos b
  have sg:0<(S:ℝ):=by exact_mod_cast sp
  have hilt:(hi:ℝ)<S:=by exact_mod_cast room
  obtain ⟨l,h⟩:=damping_enclosure bp
  have L:(lo:ℝ)≤r*S:=lower.trans (mul_le_mul_of_nonneg_right l sg.le)
  have H:r*S≤(hi:ℝ):=(mul_le_mul_of_nonneg_right h sg.le).trans upper
  have Z:(z:ℝ)≤S*v:=horner_lower (numer b) sp (Real.exp_pos _).le L H 0 (20*b)
  have C:2*(S:ℝ)*S<(z:ℝ)*(3000000*((S:ℝ)-hi)):=by exact_mod_cast cert
  have D:0<3000000*((S:ℝ)-hi):=by positivity
  have good: 2*(S:ℝ)*S<S*v*(3000000*((S:ℝ)-hi)):=C.trans_le (mul_le_mul_of_nonneg_right Z D.le)
  have big:2*(S:ℝ)<v*(3000000*((S:ℝ)-hi)):=by
    apply (mul_lt_mul_iff_right₀ sg).mp
    linarith only [good]
  have vp:0<v:=by by_contra! nv;have NN:=mul_nonpos_of_nonpos_of_nonneg nv D.le;linarith
  have rp:r<1:=by
    dsimp [r,damping]
    rw [Real.exp_lt_one_iff,neg_lt_zero]
    exact div_pos Real.pi_pos (by positivity)
  have analytic:=squarefree_cut_bound eq sq (20*b)
  rw [poly_central] at analytic
  change ‖radialValue (jacChar b)-(v:ℂ)‖≤2*r^(20*b)/(1-r) at analytic
  have tight:2*r^(20*b)/(1-r)<v:=by
    apply (div_lt_iff₀ (sub_pos.mpr rp)).mpr
    have B:=mul_le_mul_of_nonneg_left (show (S:ℝ)-hi≤(1-r)*S by linarith only [H]) vp.le
    have R: 2*(r^(20*b))<2/3000000:=by linarith only [damping_tail bp]
    have T: (2/3000000:ℝ)<v*(1-r):=by
      apply (mul_lt_mul_iff_left₀ sg).mp
      nlinarith only [B,big]
    exact R.trans T
  have Q:=Complex.abs_re_le_norm (radialValue (jacChar b)-(v:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at Q
  have A:=abs_le.mp (Q.trans analytic)
  linarith only [A.1,tight]
#print axioms certified_positive
end PowerfulEuclid.CoefficientGrowth.GaussianShells
