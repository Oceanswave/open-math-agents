import OMAReductions.R_mo_191889_R1_H1_R1_H1_R2_H1_R1
import Mathlib
namespace PowerfulEuclid.CongruentCurve
open Set

def abscissae (N:ℚ):Set ℚ:={x|∃y:ℚ,y^2=x*(x^2-N^2)}
def squareAbscissae (N:ℚ):Set ℚ:={x|0<x ∧ (∃t:ℚ,x=t^2) ∧ x∈abscissae N}

theorem triangle_square {a b k N:ℚ} (kp:0<k) (py:a^2+b^2=k^2) (area:a*b=2*N):
    (k/2)^2∈squareAbscissae N:=by
  refine ⟨sq_pos_of_pos (by positivity),⟨_,rfl⟩,(k*(a^2-b^2)/8),?_⟩
  have four:(a*b)^2=(2*N)^2:=congrArg (fun t:ℚ=>t^2) area
  linear_combination (norm:=ring_nf) (k^2/64)*(a^2+b^2+k^2)*py-(k^2/16)*four

theorem double_formula {x y N:ℚ} (curve:y^2=x*(x^2-N^2)) (yz:y≠0):
    ((x^2+N^2)/(2*y))^2 ∈ abscissae N:=by
  let t:=(3*x^2-N^2)/(2*y)
  let z:=((x^2+N^2)/(2*y))^2
  have slope:2*y*t=3*x^2-N^2:=by dsimp [t];field_simp
  have eq:z=t^2-2*x:=by
    dsimp [t,z]
    field_simp
    linear_combination 8*x*curve
  refine ⟨t*(z-x)+y,?_⟩
  change (t*(z-x)+y)^2=z*(z^2-N^2)
  linear_combination curve+(z-x)*slope-(z-x)^2*eq

private theorem self_two:padicValRat 2 (2:ℚ)=1:=padicValRat.self (by decide : 1<2)

theorem lower_valuation {N x:ℚ} (Np:0<N) (odd:Odd (padicValRat 2 N)) (hx:x∈squareAbscissae N):
    ∃z∈squareAbscissae N,padicValRat 2 z<padicValRat 2 x:=by
  obtain ⟨xp,⟨t,xt⟩,y,curve⟩:=hx
  have distinct:padicValRat 2 x≠padicValRat 2 N:=by
    obtain ⟨w,hw⟩:=odd
    rw [xt,padicValRat.pow,hw]
    norm_num
    omega
  have xn:x^2≠N^2:=by
    intro h
    have e:=congrArg (padicValRat 2) h
    rw [padicValRat.pow,padicValRat.pow] at e
    norm_num at e
    omega
  have diff:x^2-N^2≠0:=sub_ne_zero.mpr xn
  have yz:y≠0:=fun z=>by rw [z,zero_pow (by decide),eq_comm] at curve;exact mul_ne_zero xp.ne' diff curve
  have plus:0<x^2+N^2:=add_pos (sq_pos_of_pos xp) (sq_pos_of_pos Np)
  have ne:padicValRat 2 (x^2)≠padicValRat 2 (N^2):=by
    rw [padicValRat.pow,padicValRat.pow];norm_num;omega
  have plusV:=padicValRat.add_eq_min plus.ne' (pow_ne_zero _ xp.ne') (pow_ne_zero _ Np.ne') ne
  have minusV:=padicValRat.add_eq_min (p:=2) (q:=x^2) (r:=-(N^2))
    (by simpa only [←sub_eq_add_neg] using diff) (pow_ne_zero _ xp.ne') (neg_ne_zero.mpr (pow_ne_zero _ Np.ne'))
    (by rwa [padicValRat.neg])
  rw [←sub_eq_add_neg,padicValRat.neg] at minusV
  have same:=plusV.trans minusV.symm
  let u:ℚ:=(x^2+N^2)/(2*y)
  have nz:u≠0:=div_ne_zero plus.ne' (mul_ne_zero (by norm_num) yz)
  refine ⟨u^2,⟨sq_pos_of_ne_zero nz,⟨u,rfl⟩,double_formula curve yz⟩,?_⟩
  have factor:=congrArg (padicValRat 2) curve
  rw [padicValRat.pow,padicValRat.mul xp.ne' diff] at factor
  have cap:padicValRat 2 (x^2+N^2)≤padicValRat 2 (x^2):=plusV.trans_le (min_le_left ..)
  rw [padicValRat.pow] at cap
  dsimp only [u]
  rw [padicValRat.pow,padicValRat.div plus.ne' (mul_ne_zero (by norm_num) yz),padicValRat.mul (by norm_num : (2:ℚ)≠0) yz,self_two]
  norm_num at factor cap ⊢
  omega

theorem triangle_infinite {a b k N:ℚ} (kp:0<k) (Np:0<N) (odd:Odd (padicValRat 2 N))
    (py:a^2+b^2=k^2) (area:a*b=2*N):(abscissae N).Infinite:=by
  intro fin
  have sub:squareAbscissae N⊆abscissae N:=fun x hx=>hx.2.2
  obtain ⟨x,hx,low⟩:=Set.exists_min_image (squareAbscissae N) (padicValRat 2) (fin.subset sub) ⟨_,triangle_square kp py area⟩
  obtain ⟨z,hz,h⟩:=lower_valuation Np odd hx
  exact h.not_ge (low z hz)

theorem odd_twice {b:ℕ} (hp:0<b) (res:b%8=1):Odd (padicValRat 2 (2*(b:ℚ))):=by
  have nz:(b:ℚ)≠0:=by exact_mod_cast hp.ne'
  have v:padicValNat 2 b=0:=padicValNat.eq_zero_of_not_dvd (by omega)
  rw [padicValRat.mul (by norm_num) nz,self_two,padicValRat.of_nat,v]
  decide
end PowerfulEuclid.CongruentCurve
open PowerfulEuclid.CongruentCurve
theorem OMA.solution : OMA.R_mo_191889_R1_H1_R1_H1_R2_H1_R1.H2:=by
  intro b bp res a d k kp py area
  have Np:0<2*(b:ℚ):=by positivity
  have prod:a*d=2*(2*(b:ℚ)):=by linarith only [area]
  exact triangle_infinite kp Np (odd_twice bp res) py prod
